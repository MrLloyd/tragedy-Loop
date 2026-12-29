"""三种构建的同输入复测。只验收，未改生产启动器或已有基准。"""
import argparse
import csv
import datetime as dt
import io
import itertools
import json
import platform
import statistics as stats
import subprocess as sp
import sys
import threading
import time
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
EDGE = HERE.parent / "edge-bench"
sys.path.insert(0, str(EDGE))
from append_probe import cpu_ns
from bench import b, check, sha, controls, reference, MORE, NEW, CHANGES, latency
from report import verify, complete, band

NAMES = ("base", "edge", "bucket")
DIGEST = dict(zip(NAMES, (b.SOLVER, NEW, "8edf66f5b7131a7595deb9fecb9d89b143eb376ecbfaf76179f8aafde56997f7"), strict=True))
ORDER = tuple(itertools.permutations(NAMES))
SOURCE = {**CHANGES, "Protagonist/StepReuse.lean": "7755cbed831d9ca60fa23eff61f379bec306e56b3c2d4fee325396c9d9b430b1"}


def jobs():
    for i, (row, query) in enumerate(b.inputs()):
        for name in ORDER[i % 6]:
            yield name, row, [query], None
    for i in range(3):
        seq = NAMES[i:] + NAMES[:i]
        for group, (queries, ref) in enumerate(zip(controls(), reference(), strict=True)):
            for name in seq:
                yield name, {"id": f"c{group}-{i}"}, queries, ref["lines"]


def provenance():
    check(b.c.sizeof(b.H) == 8, "需要 64 位")
    lock = json.loads((b.HERE / "lock.json").read_bytes())
    current = set(lock) | {f.relative_to(b.LEAN).as_posix()
                           for f in (b.LEAN/"Protagonist").rglob("*.lean")}
    changes = {p:sha((b.LEAN/p).read_bytes()) for p in current
               if sha((b.LEAN/p).read_bytes()) != lock.get(p)}
    check(changes == SOURCE, "源码锁")
    receipt = (b.AUDIT/"release.json").read_bytes()
    release = json.loads(receipt)
    old = latency.load("baseline")[0]["env"]
    check(sha(receipt) == old["release"] and release["protagonist.exe"] == b.SOLVER
          and release["启动检查"] == sha(b.START.read_bytes()) == old["launcher"]
          and release["正式正向"] == b.FORWARD, "正式版本")
    scripts = [Path(__file__), EDGE/"bench.py", EDGE/"append_probe.py", EDGE/"report.py",
               b.HERE/"baseline.py", b.HERE/"latency.py", b.HERE/"reference.json", b.HERE/"lock.json"]
    return dict(changes=changes, release=old["release"], launcher=old["launcher"], binaries=DIGEST,
                scripts={p.relative_to(b.HERE).as_posix():sha(p.read_bytes()) for p in scripts},
                forward=b.FORWARD, work=1, limit=b.LIMIT)


def sample(exe, name, src, requests, expected, stop, until):
    check(sha(exe.read_bytes()) == DIGEST[name], "程序变动")
    trace = []
    row = dict(src, program=name, exe=DIGEST[name], query_sha=sha(requests[0]), trace=trace,
               time=dt.datetime.now().astimezone().isoformat(), result="超时")
    armed, done, interrupted = (threading.Event() for _ in range(3))
    limit = b.LIMIT if expected is None else 180_000_000_000
    with sp.Popen([exe], stdin=-1, stdout=-1) as p:
        def send(buf):
            p.stdin.write(buf)
            p.stdin.flush()
            return p.stdout.readline()

        def watch():
            if not armed.wait(30):
                interrupted.set()
                p.kill()
                return
            while not done.is_set():
                left = (start + limit - b.clock()) / 1e9
                if left <= 0:
                    break
                if done.wait(min(0.25, left)):
                    return
                if stop.exists() or time.time() >= until:
                    interrupted.set()
                    break
            if not done.is_set():
                row["killed"] = b.clock()
                p.kill()

        start = b.clock()
        timer = threading.Thread(target=watch)
        timer.start()
        try:
            hello = send(b"{}\n")
            h = json.loads(hello)
            check(h["status"] == "invalid" and h["version"] is None and h["results"] == [], "握手")
            row.update(pid=p.pid, hello_sha=sha(hello))
            start = b.clock()
            armed.set()
            while True:
                i = len(trace)
                buf = requests[i] if i < len(requests) else MORE
                t = dict(batch=i+1, page=b.PAGES[i%3]+str(i//3) if expected is None else json.loads(buf)["op"],
                         request=sha(buf), response=None)
                if expected is not None:
                    cpu = cpu_ns(p)
                t["begin"] = b.clock() - start
                if t["begin"] >= limit:
                    break
                trace.append(t)
                try:
                    line = send(buf)
                except OSError:
                    if b.clock() - start < limit:
                        raise
                    line = b""
                t["received"] = b.clock() - start
                if line:
                    t.update(response=sha(line), size=len(line))
                if t["received"] >= limit:
                    break
                if expected is not None:
                    t["cpu"] = cpu_ns(p) - cpu
                    check(line == expected[i].encode(), "固定回复有差异")
                    t["end"] = b.clock() - start
                    if len(trace) == len(requests):
                        row.update(result="完成", ns=t["end"])
                        break
                    continue
                hits = b.validate(json.loads(line), not i)
                t.update(count=len(hits), end=b.clock()-start)
                if t["end"] >= limit:
                    break
                if hits:
                    key = hits[0]["key"]
                    row.update(result="命中", first=key, first_sha=sha(key.encode()))
                    break
        finally:
            done.set()
            armed.set()
            timer.join()
            at = row.pop("killed", b.clock())
            p.kill()
            row["exit"] = p.wait()
            row.update(kill_ns=at-start, exit_delay_ns=b.clock()-at,
                       peak_bytes=b.peak(b.H(int(p._handle))))
    check(not interrupted.is_set(), "已停止")
    if expected is None:
        b.summarize(row)
    else:
        check(row["result"] == "完成", "固定请求未完成")
    return row


def verify_row(row, name, src, req, expected):
    check(row["program"] == name and row["exe"] == DIGEST[name] and
          row["id"] == src["id"] and row["peak_bytes"] > 0, "采样身份")
    if expected is None:
        verify(row, src, req[0])
        return
    check(row["result"] == "完成", "固定请求")
    for q, line, t in zip(req, expected, row["trace"], strict=True):
        check(t["request"] == sha(q) and t["response"] == sha(line.encode())
              and t["size"] == len(line.encode()) and t["page"] == json.loads(q)["op"]
              and 0 <= t["begin"] <= t["received"] <= t["end"] and t["cpu"] >= 0, "固定序列")


def save(out, file, items):
    buf = io.StringIO()
    csv.writer(buf, delimiter="\t", lineterminator="\n").writerows(items)
    data = buf.getvalue().encode()
    dest = out / file
    if not dest.exists():
        with dest.open("xb") as f:
            f.write(data)
    check(dest.read_bytes() == data, file)


def report(out):
    env = json.loads((out/"env.json").read_bytes())
    check(env["provenance"] == provenance(), "采样环境")
    rows = list(map(json.loads, (out/"raw.jsonl").read_bytes().splitlines()))
    groups = {}
    for job, r in zip(jobs(), rows, strict=True):
        verify_row(r, *job)
        groups.setdefault(r["id"], {})[r["program"]] = r
    check(len(groups) == 42 and len({r["hello_sha"] for r in rows}) == 1, "组数或握手")
    info = [["编号","模组","权限","阶段","程序","次序","档","用时毫秒","完成页","首键摘要","一秒位","五秒位","最长页","峰值字节"]]
    detail = [["编号","程序","次序","批号","操作","墙钟毫秒","CPU毫秒","峰值字节","回复摘要"]]
    pairs = [["编号","先后","程序甲","程序乙","共同页","甲毫秒","乙毫秒","乙减甲毫秒","首批差","其余提示差","结构差","原串差","起始与页间差"]]
    ms = lambda t: f"{t/1e6:.4f}"
    for k, g in groups.items():
        for i, (name,r) in enumerate(g.items(), 1):
            if k.startswith("c"):
                for t in r["trace"]:
                    detail.append([k,name,i,t["batch"],t["page"],ms(t["received"]-t["begin"]),
                                   ms(t["cpu"]),r["peak_bytes"],t["response"]])
                continue
            info.append([k,r["module"],r["audience"],r["phase"],name,i,band(r),ms(r["ns"]),
                         r["returned"],r.get("first_sha","-"),r.get("at_1s","已中"),r.get("at_5s","已中"),
                         r["longest"],r["peak_bytes"]])
    for name in NAMES:
        selected = [g[name] for k,g in groups.items() if not k.startswith("c")]
        print(name, Counter(band(r) for r in selected), "随机峰值",max(r["peak_bytes"] for r in selected))
        for c in (0,1):
            part = [groups[f"c{c}-{i}"][name] for i in range(3)]
            ticks = [r["trace"] if not c else r["trace"][-1:] for r in part]
            print("c"+str(c), "累计墙钟、CPU中位毫秒、进程峰值范围",
                  ms(stats.median(sum(t["received"]-t["begin"] for t in ts) for ts in ticks)),
                  ms(stats.median(sum(t["cpu"] for t in ts) for ts in ticks)),
                  min(r["peak_bytes"] for r in part),max(r["peak_bytes"] for r in part))
    for left,right in itertools.combinations(NAMES,2):
        totals = [0,0]
        pages = 0
        ratios, deltas = [], []
        for k,g in groups.items():
            if k.startswith("c"):
                continue
            a,z = g[left],g[right]
            if "first_sha" in a and "first_sha" in z:
                check((a["returned"],a["first_sha"]) == (z["returned"],z["first_sha"]), "首键差异 "+k)
            count = min(a["returned"],z["returned"])
            if not count:
                pairs.append([k,",".join(g),left,right,0]+[""]*8)
                continue
            pages += count
            changes = [0]*4
            for i in range(count):
                x,y = a["trace"][i],z["trace"][i]
                check(complete(x) and complete(y) and
                      all(x[h] == y[h] for h in ("batch","page","request","response","size","count")),
                      f"{k} {left} {right} 第{i+1}批")
                changes[0 if not i else 1+i%3] += y["end"]-y["begin"]-x["end"]+x["begin"]
            t,u = [r["trace"][count-1]["end"] for r in (a,z)]
            totals[0] += t
            totals[1] += u
            deltas.append((u-t,k))
            ratios.append(u/t)
            pairs.append([k,",".join(g),left,right,count,ms(t),ms(u),ms(u-t),*map(ms,changes),ms(u-t-sum(changes))])
        print(left,right,len(ratios),"共同页",pages,"毫秒",*map(ms,totals),"中位比",stats.median(ratios),
              "快",sum(x<1 for x in ratios),"慢",sum(x>1 for x in ratios),"最大差值纳秒及编号",max(deltas))
    save(out,"cases.tsv",info)
    save(out,"control.tsv",detail)
    save(out,"pairs.tsv",pairs)


def collect(args):
    check(args.stop and args.until and args.until.tzinfo, "需要停止标志和带时区截止时间")
    until = args.until.timestamp()
    programs = dict(zip(NAMES, [*args.sample, b.BIN/"protagonist.exe"], strict=True))
    check(sha((b.BIN/"forward.exe").read_bytes()) == b.FORWARD, "正向摘要")
    for name, p in programs.items():
        check(sha(p.read_bytes()) == DIGEST[name], name)
    env = dict(provenance=provenance(), system=platform.platform(), python=sys.version,
               time=dt.datetime.now().astimezone().isoformat(), threads=b.os.cpu_count(),
               lean=sp.check_output(["lean","--version"]).decode().strip())
    out = args.out
    spec = list(jobs())
    if not out.exists():
        out.mkdir()
        (out/"env.json").write_text(json.dumps(env, indent=2, ensure_ascii=False), encoding="utf8")
    else:
        old = json.loads((out/"env.json").read_bytes())
        check(all(env[k] == old[k] for k in env if k!="time"), "环境变化")
    raw = out/"raw.jsonl"
    saved = list(map(json.loads, raw.read_bytes().splitlines())) if raw.exists() else []
    for r,job in zip(saved,spec[:len(saved)],strict=True):
        verify_row(r,*job)
    with raw.open("a", encoding="utf8", newline="\n") as f:
        for name, src, req, expected in spec[len(saved):]:
            check(not args.stop.exists() and time.time() < until, "已停止")
            r = sample(programs[name], name, src, req, expected, args.stop, until)
            verify_row(r,name,src,req,expected)
            print(json.dumps(r,ensure_ascii=False),file=f,flush=True)
            print(name,r["id"],r["result"],r["ns"],flush=True)


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--out",type=Path,default=HERE/"paired")
    ap.add_argument("--sample",nargs=2,type=Path)
    ap.add_argument("--stop",type=Path)
    ap.add_argument("--until",type=dt.datetime.fromisoformat)
    args = ap.parse_args()
    if args.sample:
        collect(args)
    report(args.out)
