"""隔离复核 c1 正常追加。只向上次对照所锁两份程序交同一对请求。"""
import argparse
import ctypes as c
import datetime as dt
import json
import statistics
import subprocess
import threading
import time
from pathlib import Path

from bench import HERE, NEW, b, check, controls, reference, sha


def cpu_ns(process):
    # KernelTime 和 UserTime 各以 100ns 计，含进程内所有线程。
    times = [c.c_ulonglong() for _ in range(4)]
    b.win(b.k.GetProcessTimes(b.H(int(process._handle)), *(c.byref(t) for t in times)))
    return sum(t.value for t in times[2:]) * 100


def sample(exe, kind, stop, cutoff):
    digest = sha(exe.read_bytes())
    check(digest == (NEW if kind == "new" else b.SOLVER), "待测程序变动")
    expected = reference()[1]["lines"]
    messages = controls()[1]
    check(len(expected) == len(messages) == 2, "受控样例长度")
    done = threading.Event()
    with subprocess.Popen([exe], stdin=-1, stdout=-1) as proc:
        def watch():
            deadline = min(cutoff, time.time() + 180)
            while not done.wait(0.25):
                if stop.exists() or time.time() >= deadline:
                    proc.kill()
                    return

        timer = threading.Thread(target=watch)
        timer.start()
        try:
            proc.stdin.write(b"{}\n")
            proc.stdin.flush()
            check(json.loads(proc.stdout.readline())["status"] == "invalid", "预热失败")
            data = dict(program=kind, digest=digest, start=dt.datetime.now().astimezone().isoformat())
            for op, query, want in zip(("open", "append"), messages, expected, strict=True):
                before = cpu_ns(proc)
                start = time.perf_counter_ns()
                proc.stdin.write(query)
                proc.stdin.flush()
                line = proc.stdout.readline()
                wall = time.perf_counter_ns() - start
                cpu = cpu_ns(proc) - before
                check(line == want.encode(), "回复不等或测量中断")
                data[op] = dict(request=sha(query), response=sha(line), ns=wall, cpu_ns=cpu)
            data["peak"] = b.peak(b.H(int(proc._handle)))
        finally:
            done.set()
            timer.join()
            proc.kill()
    return data


def inspect(rows):
    order = ["original", "new", "new", "original"] * 2
    check([r["program"] for r in rows] == order, "程序顺序或数量")
    for r in rows:
        check(r["digest"] == (NEW if r["program"] == "new" else b.SOLVER), "程序摘要")
        for op, buf, want in zip(("open", "append"), controls()[1], reference()[1]["lines"], strict=True):
            v = r[op]
            check(v["request"] == sha(buf) and v["response"] == sha(want.encode())
                  and v["ns"] > 0 and v["cpu_ns"] >= 0 and r["peak"] > 0, op)
    for field in ("ns", "cpu_ns"):
        for kind in ("original", "new"):
            vals = [x["append"][field] / 1e9 for x in rows if x["program"] == kind]
            print(field, kind, vals, "中位", statistics.median(vals))
        pairs = [dict((x["program"], x["append"][field]) for x in rows[i:i+2]) for i in range(0, 8, 2)]
        print("每对差值", [(p["new"] - p["original"]) / 1e9 for p in pairs])


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--original", type=Path)
    parser.add_argument("--out", type=Path, default=HERE / "paired" / "append.jsonl")
    parser.add_argument("--stop", type=Path)
    parser.add_argument("--until", type=dt.datetime.fromisoformat)
    args = parser.parse_args()
    if args.original:
        check(args.stop and args.until and args.until.tzinfo, "采样须给停止标志与带时区截止时间")
        cutoff = args.until.timestamp()
        programs = [("original", args.original), ("new", b.BIN / "protagonist.exe")]
        with args.out.open("x", encoding="utf8", newline="\n") as f:
            for kind, path in (programs + programs[::-1]) * 2:
                check(not args.stop.exists() and time.time() < cutoff, "到点停测")
                result = sample(path, kind, args.stop, cutoff)
                print(json.dumps(result), file=f, flush=True)
                print(kind, result["append"]["ns"], flush=True)
    inspect(list(map(json.loads, args.out.read_bytes().splitlines())))
