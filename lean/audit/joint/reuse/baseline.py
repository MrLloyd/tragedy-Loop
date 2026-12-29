"""Windows x64 原链首键验收。只接受冻结的两批输入。"""
import ctypes as c
import hashlib
import json
import os
import platform
import re
import subprocess as sp
import sys
import threading
import time
from datetime import datetime
from pathlib import Path

HERE = Path(__file__).resolve().parent
AUDIT = HERE.parent
LEAN = AUDIT.parents[1]
BIN = LEAN / ".lake/build/bin"
START = LEAN / "Protagonist/run_protagonist.py"
SOLVER = "7c9b21691b716a263c303edc2a385ec54d1342b4703bc2440444b448fc95be28"
FORWARD = "931c8fd1c8f11c7343ee024d41d5c6e35feb13c9b4d17411b91776fe335bf5fe"
FILES = [
    (291217, 24, "24a71e6394c8494d4e254815c20da7da7ce252475cbe693d4c240adfb0c010c7"),
    (291218, 41, "cbca18e5ad2f527d06f209b3430f9f749dbe58159d2f5d28b1ae107fcc9b40e5"),
]
clock = time.perf_counter_ns
LIMIT = 5_000_000_000
PAGES = ("提示", "结构", "原串")


def check(ok, why):
    if not ok:
        raise ValueError(why)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def wire(q):
    return (json.dumps(q, ensure_ascii=False) + "\n").encode()


def inputs():
    for seed, depth, digest in FILES:
        raw = (AUDIT / f"random-{seed}.jsonl").read_bytes()
        check(sha(raw) == digest and len(raw.splitlines()) == 18, "原记录变动")
        for n, line in enumerate(raw.splitlines(), 1):
            d = json.loads(line)
            q = d["query"]
            a, vs = q["audience"], q["views"]
            check((d["seed"], d["number"], d.get("depth", depth), d["program"], d["forward"])
                  == (seed, n, depth, SOLVER, FORWARD), "来源或顺序错误")
            check(q["op"] == "open" and type(q["work"]) is int and q["work"] == 1
                  and isinstance(q["choiceGroups"], list)
                  and all(v["initial"]["m"] == d["module"] for v in vs), "请求错误")
            if a == "joint":
                check(q["authorized"] is True and [v["seat"] for v in vs] == list("012"), "联合授权")
            else:
                check(a in list("012") and len(vs) == 1 and "authorized" not in q
                      and vs[0].get("seat", a) == a, "单席权限")
            yield dict(id=f"{seed%100}-{n}", depth=depth, module=d["module"], phase=d["phase"],
                       audience=a, steps=len(d["labels"]), messages=[len(v["messages"]) for v in vs],
                       old=d["result"], old_ms=d["ms"], row_sha=sha(line)), wire(q)


def metadata():
    receipt = (AUDIT / "release.json").read_bytes()
    r = json.loads(receipt)
    exe = sha((BIN / "protagonist.exe").read_bytes())
    launcher = sha(START.read_bytes())
    check(r["启用"] is True and r["protagonist.exe"] == exe and
          r["正式正向"] == sha((BIN / "forward.exe").read_bytes()) == FORWARD and
          r["启动检查"] == launcher == "61a3044ba5fd3025d2869e1fb0d2b70901555ee8355f0959a1e84143ff03764e",
          "发布或启动器不匹配")
    return dict(time=datetime.now().astimezone().isoformat(), python=sys.version,
                system=platform.platform(), cpu=os.getenv("PROCESSOR_IDENTIFIER"), threads=os.cpu_count(),
                lean=(LEAN / "lean-toolchain").read_text().strip(), solver=exe, forward=FORWARD,
                launcher=launcher, release=sha(receipt), script=sha(Path(__file__).read_bytes()),
                files=FILES, work=1, deadline_ns=LIMIT)


# 只管理本条匿名作业。启动器在加入作业之前阻塞，避免子进程逃出截止控制。
k = c.WinDLL("kernel32", use_last_error=True)
H = c.c_void_p
k.CreateJobObjectW.restype = k.OpenProcess.restype = H


def win(result):
    if not result:
        raise c.WinError(c.get_last_error())
    return result


def solver_handle(job, parent):
    ids = (c.c_size_t * 4)()
    win(k.QueryInformationJobObject(job, 3, c.byref(ids), c.sizeof(ids), None))
    pid, = [i for i in ids[1:] if i and i != parent]
    return H(win(k.OpenProcess(0x100410, False, pid)))


def peak(handle):
    counters = (c.c_size_t * 10)()
    win(k.K32GetProcessMemoryInfo(handle, c.byref(counters), c.sizeof(counters)))
    return counters[1]  # PROCESS_MEMORY_COUNTERS.PeakWorkingSetSize，64 位


def validate(ans, first):
    hits = ans["results"]
    check(ans["status"] == "partial" and ans["complete"] is False and
          type(ans["version"]) is int and ans["version"] == 1 and isinstance(hits, list)
          and (not first or isinstance(ans["boundary"], str)), "答复状态或版本异常")
    for h in hits:
        check(isinstance(h["key"], str) and h["key"] and isinstance(h["candidate"], dict)
              and h["candidate"], "异常键或候选")
    check(len({h["key"] for h in hits}) == len(hits), "批内重复键")
    return hits


def measure(row, query):
    job = H(win(k.CreateJobObjectW(None, None)))
    gate = "import os,runpy,sys; os.read(0,1); runpy.run_path(sys.argv[1],run_name='__main__')"
    p = sp.Popen([sys.executable, "-B", "-X", "utf8", "-c", gate, START],
                 stdin=sp.PIPE, stdout=sp.PIPE, stderr=sp.DEVNULL)
    trace = row["trace"] = []
    row.update(result="异常", pid=p.pid, query_sha=sha(query))
    handle = start = None
    stop = threading.Event()
    ready = threading.Event()

    def kill():
        row["kill_at"] = clock()
        win(k.TerminateJobObject(job, 9))

    def watchdog():
        if not ready.wait(30):
            kill()
        elif start and not stop.wait(max(0, (start + LIMIT - clock()) / 1e9)):
            kill()

    timer = threading.Thread(target=watchdog)
    try:
        win(k.AssignProcessToJobObject(job, H(int(p._handle))))
        timer.start()
        p.stdin.write(b"!{}\n")
        p.stdin.flush()
        hello = p.stdout.readline()
        row.update(hello_sha=sha(hello), hello_request=sha(b"{}\n"))
        h = json.loads(hello)
        check(h["status"] == "invalid" and h["version"] is None and h["results"] == [], "握手失败")
        handle = solver_handle(job, p.pid)
        more = wire(dict(op="more", version=1, work=1))
        start = clock()
        ready.set()
        while True:
            i = len(trace)
            buf = more if i else query
            t = dict(batch=i+1, page=PAGES[i%3]+str(i//3), request=sha(buf), response=None)
            t["begin"] = clock()-start
            if t["begin"] >= LIMIT:
                row["result"] = "超时"
                break
            trace.append(t)
            p.stdin.write(buf)
            p.stdin.flush()
            line = p.stdout.readline()
            t["received"] = clock()-start
            if line:
                t["response"] = sha(line)
            if t["received"] >= LIMIT:
                row["result"] = "超时"
                break
            ans = json.loads(line)
            hits = validate(ans, i == 0)
            t.update(count=len(hits), end=clock()-start)
            if not i:
                row["boundary"] = ans["boundary"]
            if t["end"] >= LIMIT:
                row["result"] = "超时"
                break
            if hits:
                row.update(result="命中", first_sha=sha(hits[0]["key"].encode()))
                break
    except (OSError, ValueError, KeyError, TypeError) as e:
        row["error"] = str(e)
    finally:
        stop.set()
        ready.set()
        if timer.ident:
            timer.join()
        if "kill_at" not in row and timer.ident:
            kill()
        if p.poll() is None and not timer.ident:
            p.kill()
        row["exit"] = p.wait()
        if handle:
            check(k.WaitForSingleObject(handle, 10000) == 0, "子进程未退出")
            row["exit_delay_ns"] = clock()-row["kill_at"]
            row["peak_bytes"] = peak(handle)
            k.CloseHandle(handle)
        p.stdin.close()
        p.stdout.close()
        k.CloseHandle(job)
        if start:
            row["kill_ns"] = row["kill_at"]-start
        row.pop("kill_at", None)
    if row["result"] != "异常":
        summarize(row)


def summarize(row):
    ts = row["trace"]
    elapsed = LIMIT if row["result"] == "超时" else ts[-1]["end"]
    row.update(ns=elapsed, returned=sum(t.get("end", LIMIT) < LIMIT for t in ts))
    sums = dict.fromkeys(PAGES, 0)
    durations = []
    for i, t in enumerate(ts):
        dt = min(t.get("end", LIMIT), elapsed)-t["begin"]
        sums[PAGES[i%3]] += dt
        durations.append(dt)
        if t["begin"] <= 10**9 < t["begin"]+dt:
            row["at_1s"] = t["page"]
    j = durations.index(max(durations))
    row.update(totals_ns=sums, longest=ts[j]["page"], longest_ns=durations[j])
    if elapsed > 10**9:
        row.setdefault("at_1s", "批间")
    if row["result"] == "超时":
        row["at_5s"] = ts[-1]["page"] if ts[-1].get("end", LIMIT) >= LIMIT else "批间"


def main(name):
    check(re.fullmatch(r"(baseline|latency)[A-Za-z0-9_-]*", name), "仅允许基线文件名")
    check(c.sizeof(H) == 8, "需要 64 位 Python")
    jobs = list(inputs())
    meta = metadata()
    check(name != "baseline" or meta["solver"] == SOLVER, "原链摘要错误")
    with (HERE / (name+".jsonl")).open("x", encoding="utf8") as out:
        for row, query in jobs:
            measure(row, query)
            print(json.dumps(dict(env=meta, **row), ensure_ascii=False), file=out, flush=True)
            print(row["id"], row["result"], row.get("ns"), row.get("error",""), flush=True)


if __name__ == "__main__":
    main(sys.argv[1])


