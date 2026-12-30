"""对两个已有构建的共同字段做离线逐批复核。仅保留摘要，不保存内部原文。"""
import argparse
from collections import Counter
from datetime import datetime
import hashlib
import json
import os
from pathlib import Path
import subprocess as sp
import sys
from tempfile import TemporaryDirectory
import time

HERE = Path(__file__).resolve().parent
PATHS = HERE.parent / "suffix-paths"
sys.path.insert(0, str(PATHS))
import measure_paths as paths
from measure_paths import b, check, sha, PROGRAMS, MORE, provenance

RAW = "da958ee75a610133465ccbfc48aef5bdfb89c94c49459903900bbc18cef07771"


def workloads():
    raw = paths.require_file(PATHS/"results/raw.jsonl", RAW)
    groups = {}
    for line, job in zip(raw.splitlines(), paths.plan(), strict=True):
        row = json.loads(line)
        paths.verify(row, job)
        groups.setdefault(row["id"], {})[row["program"]] = (row, job[1])
    check(len(groups) == 36, "配置数")
    for key, g in groups.items():
        x, (start, update) = g["base"]
        y, other = g["suffix"]
        check(other == (start, update), "对照输入")
        expected = []
        for a, c in zip(x["trace"], y["trace"]):
            if not (paths.finished(a) and paths.finished(c)):
                break
            check(a["response"] == c["response"], "旧记录不一致")
            expected.append(a["response"])
        check(len(expected) >= 2, "缺共同追加")
        # 同一授权和观察再次提交，显式消耗已有历史。前后插入过期版本。
        stale = b.wire(dict(op="more", version=1, work=1))
        again = b.wire(dict(json.loads(update), version=2))
        extra = [stale, MORE, again, MORE, b.wire(dict(op="more", version=3, work=2))]
        yield key, [start, update] + [MORE]*(len(expected)-2) + extra, expected


def compile_probe(name, root, tmp):
    root = root.resolve()
    exe = root/".lake/build/bin/protagonist.exe"
    paths.require_file(exe, PROGRAMS[name])
    lock = json.loads((b.HERE/"lock.json").read_bytes())
    if name == "suffix":
        lock.update(provenance()["changes"])
    check({p.relative_to(root).as_posix() for p in (root/"Protagonist").rglob("*.lean")} ==
          {p for p in lock if p.startswith("Protagonist/")}, "源码集合")
    for p, h in lock.items():
        paths.require_file(root/p, h)
    rsp = exe.with_suffix(".exe.rsp").read_text().splitlines()
    check("Protagonist" in rsp[0] and "Main.c.o" in rsp[0]
          and sum("Main.c.o" in r for r in rsp)==1, "原入口")
    tmp.mkdir()
    link = tmp/"probe.rsp"
    link.write_text("\n".join(rsp[1:])+"\n")
    env = dict(os.environ, LEAN_PATH=str(root/".lake/build/lib/lean"))
    src = HERE/"Probe.lean"
    c = tmp/"Probe.c"
    probe = tmp/"probe.exe"
    sp.run(["lean","-R",HERE,"-c",c,src], cwd=root, env=env, check=True, timeout=40)
    sp.run(["leanc","-O2","-o",probe,c,"@"+str(link)], cwd=root, check=True, timeout=45)
    return probe


def guard(args):
    check(not args.stop.exists() and time.time() < args.until.timestamp(), "停止")


def run(probe, fixture, args):
    guard(args)
    with sp.Popen([probe,fixture],stdout=-1,stderr=-1) as proc:
        end = time.monotonic() + 150
        try:
            while True:
                guard(args)
                check(time.monotonic() < end, "单条超时")
                try:
                    data, err = proc.communicate(timeout=0.5)
                    break
                except sp.TimeoutExpired:
                    pass
        finally:
            if proc.poll() is None:
                proc.kill()
                proc.wait()
        check(proc.returncode == 0 and not err, (proc.returncode,err[-240:]))
        return data


def analyze(key, reqs, expected, data):
    lines = data.splitlines(keepends=True)
    check(len(lines) == 2*len(reqs), "行数")
    total = len(expected)
    old = None
    h = hashlib.sha256()
    count = Counter()
    for i, req in enumerate(reqs):
        reply, state = lines[2*i:2*i+2]
        h.update(req)
        h.update(reply)
        h.update(state)
        if i < total:
            check(sha(reply) == expected[i], (key,i,"旧回复"))
        r, s = map(json.loads,(reply,state))
        q = json.loads(req)
        stale = i in (total,total+3)
        version = 1 if i == 0 else 2 if i < total+2 else 3
        check(r["version"] == s["version"] == version and not s["reason"]
              and s["recorded"] is None and s["query"]["audience"] == json.loads(reqs[0])["audience"],
              (key,i,"会话版本或授权"))
        check(r["status"] == ("invalid" if stale else "partial"), (key,i,"状态"))
        if stale:
            check(s == old, (key,i,"过期请求污染会话"))
        else:
            cont = q["op"] == "more"
            saved = old["saved"] if cont else []
            prior = old["prior"] if cont else old["saved"] if old else []
            turn = old["turn"] if cont else 0
            work = q["work"]
            check(s["turn"] == turn + max(work-len(prior),0)
                  and s["prior"] == prior[work:] and s["saved"][len(s["saved"])-len(saved):] == saved
                  and len(s["saved"]) >= len(saved), (key,i,"历史续行"))
            if cont:
                check(s["query"] == old["query"], (key,i,"续行查询变更"))
            if i == total+2:
                check(s["query"] == old["query"], (key,i,"再次提交"))
                count["fed"] += len(prior)
            count["consumed"] += min(work,len(prior))
            delta = s["saved"][:len(s["saved"])-len(saved)]
            for hit in delta:
                check(json.loads(hit["writing"]) == hit["candidate"], "原串")
                st = hit["state"]
                check(set(st) == {"log","pc","now"} and st["now"], "状态")
                for e in st["log"]:
                    check(set(e) == {"label","messages","after","next"}, "事件结构")
                if st["log"]:
                    last = st["log"][-1]
                    check(last["after"] == st["now"] and last["next"] == st["pc"], "末帧")
                count["events"] += len(st["log"])
            count["histories"] += len(delta)
            count["keys"] += len(r["results"])
        old = s
    return dict(id=key, common=total, requests=len(reqs), size=len(data), digest=h.hexdigest(),
                pending=len(old["prior"]), **{k:count[k] for k in "fed consumed histories events keys".split()})


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--base", type=Path, required=True)
    ap.add_argument("--suffix", type=Path, required=True)
    ap.add_argument("--stop", type=Path, required=True)
    ap.add_argument("--until", type=datetime.fromisoformat, required=True)
    ap.add_argument("--out", type=Path, required=True)
    args = ap.parse_args()
    check(args.until.tzinfo and "version 4.19.0," in sp.check_output(["lean","--version"]).decode(), "时间或工具链")
    jobs = list(workloads())
    check(sum(len(t) for _,_,t in jobs)==3239, "旧批数")
    with TemporaryDirectory(dir=HERE) as folder:
        tmp = Path(folder)
        probes = []
        for name in ("base","suffix"):
            guard(args)
            probes.append(compile_probe(name,getattr(args,name),tmp/name))
        fixture = tmp/"rows.jsonl"
        with args.out.open("xb") as f:
            for key, reqs, ref in jobs:
                fixture.write_bytes(b"".join(reqs))
                a,c = (run(p,fixture,args) for p in probes)
                check(a == c, (key,"两侧逐字节不一致"))
                row = analyze(key,reqs,ref,a)
                print(row,flush=True)
                f.write((json.dumps(row,sort_keys=True)+"\n").encode())
                f.flush()


if __name__ == "__main__":
    main()
