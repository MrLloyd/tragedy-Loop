"""Windows x64，直接测量已锁定的两个程序，默认只运行本树。"""
import argparse
import json
import subprocess as sp
import sys
import threading
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import baseline as b
import latency
from baseline import check, clock, sha, wire

NEW = "6a6296567f5fdd842039e037eaf298e6f7131ec29afec6de1fffceee4aa169c3"
MORE = wire(dict(op="more", version=1, work=1))
CHANGES = {
    "Protagonist/Protocol.lean": "a1f50bccc8a3eb4b29473edc7c95a27cebe163820c421d92acfa67adf77f4deb",
    "Protagonist/StepReuse.lean": "27224f61c067d7c59cec4753446bf41aa2348b86da5d4fee0f28cf309ccba677",
    "Protagonist/StepTraversal.lean": "abf9dc394c6d73ccf91fb6a85f6118dcc3c672a791132b502c1669036cc90a92",
    "Protagonist/Fairness.lean": "8f16c504b215297f2c4f91e5217c77129e44321a011e4883c466395287ded89d",
    "Protagonist/Initialization.lean": "3be97b2ba62f59c7de31a21438c096068246cf49695906f8d2862663219ba96c",
    "Protagonist/Casting.lean": "1cf584e5fb50782d10a8672614f430e560b4c941c72fcc5b0c2215ea32e7a412",
    "Protagonist/Schedule.lean": "d76e924864db398f67e71965454f80ec9d01be19b0b27233d7c3a3d44f985cf4",
}


def controls():
    a, x, *_ = map(json.loads, (b.AUDIT / "history-example.jsonl").read_bytes().splitlines())
    check(x.pop("mode") == "temporary" and x["op"] == "append", "追加样本")
    return [[wire(a)] + [MORE]*13, [wire(a), wire(x)]]


def reference():
    data = (b.HERE / "reference.json").read_bytes()
    check(sha(data) == "210f730c23e6805960ab60b14d4792b53cc8f141c4f988a90a4b0b8d016a7459", "受控基准")
    return json.loads(data)


def ready():
    cmd = "@(Get-Process -Name protagonist -ErrorAction SilentlyContinue).Count"
    while sp.check_output(["powershell.exe", "-NoProfile", "-Command", cmd]).strip() != b"0":
        time.sleep(5)


def measure(exe, row, requests, expected=None):
    ready()
    trace = row["trace"] = []
    limit = b.LIMIT if expected is None else 180_000_000_000
    start = None
    done, armed = threading.Event(), threading.Event()
    with sp.Popen([exe], stdin=-1, stdout=-1) as p:
        def watchdog():
            if not armed.wait(30) or (start and not done.wait(max(0, (start+limit-clock())/1e9))):
                row["kill_at"] = clock()
                p.kill()

        def send(buf):
            p.stdin.write(buf)
            p.stdin.flush()
            return p.stdout.readline()

        timer = threading.Thread(target=watchdog)
        timer.start()
        try:
            hello = send(b"{}\n")
            h = json.loads(hello)
            check(h["status"] == "invalid" and h["version"] is None and h["results"] == [], "预热")
            row.update(pid=p.pid, hello_sha=sha(hello), hello_request=sha(b"{}\n"),
                       query_sha=sha(requests[0]), result="超时")
            start = clock()
            armed.set()
            while True:
                i = len(trace)
                buf = requests[i] if i < len(requests) else MORE
                t = dict(batch=i+1, page=b.PAGES[i%3]+str(i//3) if expected is None else json.loads(buf)["op"],
                         request=sha(buf), response=None)
                t["begin"] = clock()-start
                if t["begin"] >= limit:
                    break
                trace.append(t)
                try:
                    line = send(buf)
                except OSError:
                    if clock()-start < limit:
                        raise
                    line = b""
                t["received"] = clock()-start
                if line:
                    t.update(response=sha(line), size=len(line))
                if t["received"] >= limit:
                    break
                ans = json.loads(line)
                if expected is not None:
                    t.update(equal=line == expected[i].encode(), end=clock()-start,
                             ms=(t["received"]-t["begin"])/1e6)
                    if len(trace) == len(requests):
                        row.update(result="完成", ns=t["end"])
                        break
                    continue
                hits = b.validate(ans, not i)
                t.update(count=len(hits), end=clock()-start)
                if not i:
                    row["boundary"] = ans["boundary"]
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
            if "kill_at" not in row:
                row["kill_at"] = clock()
                p.kill()
            row["exit"] = p.wait()
            at = row.pop("kill_at")
            if start:
                row.update(kill_ns=at-start, exit_delay_ns=clock()-at,
                           peak_bytes=b.peak(b.H(int(p._handle))))
    if expected is None:
        b.summarize(row)
    return row


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--original", type=Path)
    parser.add_argument("--out", default="rerun", choices=["records", "rerun", "paired"])
    args = parser.parse_args()
    jobs = [(r, [q], None) for r, q in b.inputs()]
    jobs += [(dict(id=f"c{i}"), qs, ref["lines"])
             for i, (qs, ref) in enumerate(zip(controls(), reference(), strict=True))]
    old = latency.load("baseline")[0]["env"]
    release = (b.AUDIT/"release.json").read_bytes()
    receipt = json.loads(release)
    check(sha(release) == old["release"] and receipt["protagonist.exe"] == b.SOLVER
          and receipt["启动检查"] == sha(b.START.read_bytes()) == old["launcher"]
          and receipt["正式正向"] == sha((b.BIN/"forward.exe").read_bytes()) == b.FORWARD, "正式锁")
    env = dict(time=b.datetime.now().astimezone().isoformat(), system=b.platform.platform(),
               threads=b.os.cpu_count(), python=sys.version, solver=sha((b.BIN/"protagonist.exe").read_bytes()),
               forward=b.FORWARD, launcher=old["launcher"], release=old["release"], files=b.FILES,
               script=sha(Path(__file__).read_bytes()), work=1, deadline_ns=b.LIMIT)
    check(env["solver"] == NEW and b.c.sizeof(b.H) == 8, "候选或平台不符")
    lock = json.loads((b.HERE/"lock.json").read_bytes())
    changes = {p: sha((b.LEAN/p).read_bytes()) for p, h in lock.items()
               if sha((b.LEAN/p).read_bytes()) != h}
    extra = {f.relative_to(b.LEAN).as_posix(): sha(f.read_bytes())
             for f in (b.LEAN / "Protagonist").rglob("*.lean")
             if f.relative_to(b.LEAN).as_posix() not in lock}
    changes.update(extra)
    check(changes == CHANGES, "源码差异")
    programs = [("new", b.BIN/"protagonist.exe", NEW)]
    if args.original:
        programs.insert(0, ("original", args.original.resolve(strict=True), b.SOLVER))
    env.update(changes=changes, locked=len(lock), lean_version=sp.check_output(["lean","--version"]).decode().strip(),
               inputs={p:sha((b.HERE/p).read_bytes()) for p in
                       ["baseline.jsonl","reference.json","baseline.py","lock.json","family.tsv","latency.py"]})
    out = HERE/args.out
    out.mkdir()
    (out/"env.json").write_text(json.dumps(env, ensure_ascii=False, indent=2), encoding="utf8")
    with (out/"raw.jsonl").open("x", encoding="utf8") as f:
        for i, (src, qs, expected) in enumerate(jobs):
            for name, exe, digest in programs[::(-1 if i%2 else 1)]:
                check(not (HERE.parents[5] / "STOP").exists(), "停止测量")
                check(sha(exe.read_bytes()) == digest, "程序不符")
                row = measure(exe, dict(src, program=name, exe=digest), qs, expected)
                print(json.dumps(row, ensure_ascii=False), file=f, flush=True)
                print(name, row["id"], row["result"], row.get("ns"), flush=True)


if __name__ == "__main__":
    main()
