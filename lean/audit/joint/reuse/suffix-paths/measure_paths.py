"""每条新路径在四种授权下各启动两个独立进程。预热、打开第一页、正常追加到首键。"""
import argparse
from collections import Counter
from datetime import datetime
import json
import platform
from pathlib import Path
import subprocess as sp
import sys
import threading
import time

from make_paths import AUDIENCES, FIXTURES, HERE, MODULES, b, check, require_file, sha, three
from compare_builds import CANDIDATE, provenance

LOCK = "799481d61fd385a4958cbb3c553a7e05149c4a4da0a36a53482f2da33a99c2ea"
PROGRAMS = {"base": b.SOLVER, "suffix": CANDIDATE}
MORE = b.wire(dict(op="more",version=2,work=1))
SECOND = 1_000_000_000


def plan():
    fixture = json.loads(require_file(FIXTURES, LOCK))
    check(fixture["version"] == b.FORWARD and
          sorted(d["module"] for d in fixture["paths"]) == sorted(MODULES), "版本或模组")
    for i, d in enumerate(fixture["paths"]):
        for j, (a, c) in enumerate(zip(AUDIENCES, d["cases"], strict=True)):
            x, y = c["start"], c["update"]
            for q in (x,y):
                check(q["audience"] == a and q["work"] == 1 and
                      set(q) <= {"op","audience","work","version","views","authorized","choiceGroups"},
                      "查询含授权以外的字段")
                check((a == "joint" and q["authorized"] is True and
                       [v["seat"] for v in q["views"]] == list("012")) or
                      (a != "joint" and len(q["views"])==1 and "authorized" not in q), "授权")
            check(x["op"]=="open" and y["op"]=="append" and y["version"]==1, "控制字段")
            for name in (("base","suffix") if (i+j)%2==0 else ("suffix","base")):
                yield dict(id=c["id"], module=d["module"], seat=a, program=name,
                           steps=len(d["labels"]), exe=PROGRAMS[name]), (b.wire(x), b.wire(y))


def metadata():
    return dict(candidate=provenance(), programs=PROGRAMS, fixture=LOCK, python=sys.version,
                system=platform.platform(), threads=b.os.cpu_count(), limit=b.LIMIT,
                scripts={p.name:sha(p.read_bytes()) for p in (HERE/"make_paths.py", Path(__file__))})


def validate(reply, version, boundary):
    check(reply["status"]=="partial" and reply["complete"] is False and
          type(reply["version"]) is int and reply["version"]==version, "响应状态或版本")
    check(not set(reply).intersection(("state","log","labels","replay","views","config")),
          "回复夹带内部记录")
    if boundary:
        check(isinstance(reply["boundary"],str), "缺边界")
    hits = reply["results"]
    check(isinstance(hits,list) and all(isinstance(h["candidate"],dict) and h["candidate"] and
          isinstance(h["key"],str) and h["key"] for h in hits) and
          len({h["key"] for h in hits})==len(hits), "候选")
    return [sha(h["key"].encode()) for h in hits]


def measure(exe, src, queries, stop, until):
    require_file(exe,src["exe"])
    row = dict(src,time=datetime.now().astimezone().isoformat(),trace=[],result="打开超时")
    with sp.Popen([exe],stdin=-1,stdout=-1) as p:
        interrupted = threading.Event()
        def exchange(req):
            p.stdin.write(req)
            p.stdin.flush()
            return p.stdout.readline()
        def stage(start, timeout, done):
            while not done.is_set():
                left = (start + timeout - b.clock())/SECOND
                if stop.exists() or time.time() >= until:
                    interrupted.set()
                    break
                if left <= 0:
                    break
                done.wait(min(left,0.2))
            if not done.is_set() and p.poll() is None:
                p.kill()

        try:
            for step,timeout in enumerate((30*SECOND,b.LIMIT,b.LIMIT)):
                done = threading.Event()
                start = b.clock()
                thread = threading.Thread(target=stage,args=(start,timeout,done))
                thread.start()
                try:
                    if step==0:
                        greeting = json.loads(exchange(b"{}\n"))
                        check(greeting["status"]=="invalid" and not greeting["results"], "握手")
                        continue
                    if step==2:
                        row["result"]="追加超时"
                    i = 0
                    while True:
                        req = queries[step-1] if not i else MORE
                        op = "open" if step==1 else ("append" if i==0 else "more")
                        tick = dict(op=op,request=sha(req),begin=b.clock()-start)
                        if tick["begin"]>=timeout:
                            break
                        row["trace"].append(tick)
                        try:
                            line = exchange(req)
                        except OSError:
                            if b.clock()-start<timeout:
                                raise
                            line = b""
                        tick["received"] = b.clock()-start
                        if tick["received"]>=timeout:
                            break
                        keys = validate(json.loads(line),step,not i)
                        tick.update(response=sha(line),size=len(line),keys=keys)
                        tick["end"] = b.clock()-start
                        if tick["end"]>=timeout:
                            break
                        if step==1:
                            row["open_ns"]=tick["end"]
                            break
                        if keys:
                            row.update(result="命中", first=keys[0], ns=tick["end"])
                            break
                        i += 1
                finally:
                    done.set()
                    thread.join()
                if step==1 and "open_ns" not in row:
                    break
        finally:
            if p.poll() is None:
                p.kill()
            p.wait()
            row["peak"] = b.peak(b.H(int(p._handle)))
        check(not interrupted.is_set(), "停止")
    return row


def finished(t):
    return t.get("end",b.LIMIT) < b.LIMIT


def verify(row, job):
    src,queries = job
    ts = row["trace"]
    check(src.items()<=row.items() and row["peak"]>0 and ts, "身份或空记录")
    last = 0
    for i,t in enumerate(ts):
        check(t["op"]==("open" if i==0 else "append" if i==1 else "more") and
              t["request"]==sha(queries[i] if i<2 else MORE), "请求")
        check((last if i>1 else 0)<=t["begin"]<b.LIMIT and t["received"]>=t["begin"], "时点")
        if not finished(t):
            check(i==len(ts)-1 and max(t["received"],t.get("end",0))>=b.LIMIT, "截断")
            break
        check(t["end"]>=t["received"] and len(t["response"])==64 and t["size"]>0, "回复")
        if i and t["keys"]:
            check(i==len(ts)-1 and row["first"]==t["keys"][0] and row["ns"]==t["end"], "首次命中")
        last=t["end"]
    check(row.get("open_ns")== (ts[0]["end"] if finished(ts[0]) else None), "打开")
    hit = len(ts)>1 and finished(ts[-1]) and bool(ts[-1]["keys"])
    check(row["result"]==("命中" if hit else "追加超时" if finished(ts[0]) else "打开超时"), "档位")


def collect(args):
    check(args.stop and args.until and args.until.tzinfo, "需停止标志和带时区截止时间")
    until = args.until.timestamp()
    programs={"base":args.base,"suffix":b.BIN/"protagonist.exe"}
    require_file(b.BIN/"forward.exe",b.FORWARD)
    for n,p in programs.items():
        require_file(p,PROGRAMS[n])
    out=args.out
    if not out.exists():
        out.mkdir()
        (out/"env.json").write_bytes(json.dumps(metadata(),ensure_ascii=False,indent=2).encode()+b"\n")
    check(json.loads((out/"env.json").read_bytes())==metadata(),"环境变化")
    raw=out/"raw.jsonl"
    jobs=list(plan())
    saved=list(map(json.loads, raw.read_bytes().splitlines())) if raw.exists() else []
    for r,job in zip(saved,jobs[:len(saved)],strict=True):
        verify(r,job)
    with raw.open("a", encoding="utf8",newline="\n") as f:
        for job in jobs[len(saved):]:
            check(not args.stop.exists() and time.time()<until,"已停止")
            row=measure(programs[job[0]["program"]],*job,args.stop,until)
            verify(row,job)
            print(json.dumps(row,ensure_ascii=False),file=f,flush=True)
            print(row["id"],row["program"],row["result"],len(row["trace"]),flush=True)


def report(out):
    env=json.loads((out/"env.json").read_bytes())
    expected=metadata()
    check(all(env[k]==v for k,v in expected.items() if k not in ("system","python","threads")), "复验版本")
    raw = list(map(json.loads,(out/"raw.jsonl").read_bytes().splitlines()))
    groups={}
    for row,job in zip(raw,plan(),strict=True):
        verify(row,job)
        groups.setdefault(row["id"],{})[row["program"]]=row
    table=[["编号","配置","授权","步数","版本","打开毫秒","打开键数","追加档位","追加毫秒",
            "追加已返","一秒位","五秒位","最长已返批","最长毫秒","峰值字节","共同追加批","共同毫秒","首键摘要"]]
    stats={n:Counter() for n in PROGRAMS}
    ms=lambda ns: f"{ns/1e6:.4f}"
    check(len(groups)==36,"组数")
    for key,g in groups.items():
        rows=list(g.values())
        common=0
        for x,y in zip(*(r["trace"] for r in rows)):
            if not (finished(x) and finished(y)):
                break
            check(all(x[k]==y[k] for k in ("op","request","response","size","keys")),
                  (key,common,"完整回复不同"))
            common+=1
        if all("first" in r for r in rows):
            check(len({(r["first"],len(r["trace"])) for r in rows})==1, "命中不同")
        for r in rows:
            ts=r["trace"]
            sent=ts[1:]
            opened="open_ns" in r
            ok=[t for t in sent if finished(t)]
            band=("≤1秒" if r.get("ns",b.LIMIT)<=SECOND else ">1秒" if "first" in r else r["result"])
            position=lambda at: next((i for i,t in enumerate(sent,1) if t.get("end",b.LIMIT)>=at),"-")
            longest=max(range(len(ok)),key=lambda i:ok[i]["end"]-ok[i]["begin"], default=None)
            spent=ts[common-1]["end"] if common>1 else 0
            s=stats[r["program"]]
            s[band]+=1
            s["已返"]+=len(ok)
            s["共同追加批"]+=max(common-1,0)
            s["共同打开批"]+=int(common>0)
            s["共同追加纳秒"]+=spent
            s["打开有键"]+=int(opened and bool(ts[0]["keys"]))
            s["最大峰值"]=max(s["最大峰值"],r["peak"])
            table.append([key,r["module"],r["seat"],r["steps"],r["program"],ms(r.get("open_ns",b.LIMIT)),
                          len(ts[0]["keys"]) if opened else "-",band,ms(r.get("ns",b.LIMIT)) if opened else "-",
                          len(ok),position(SECOND),position(b.LIMIT),longest+1 if ok else "-",
                          ms(ok[longest]["end"]-ok[longest]["begin"]) if ok else "-",r["peak"],
                          max(common-1,0),ms(spent) if common>1 else "-",r.get("first","-")])
    for n,st in stats.items():
        print(n,dict(st))
    three.save(out,"cases.tsv",table)


if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("--out",type=Path, default=HERE/"results")
    ap.add_argument("--base",type=Path)
    ap.add_argument("--stop",type=Path)
    ap.add_argument("--until",type=datetime.fromisoformat)
    args=ap.parse_args()
    if args.base:
        collect(args)
    report(args.out)
