"""复核固定追加的堆图。只写临时目录，证据只输出总数。"""
import json
from pathlib import Path
import subprocess as sp
import sys
import tempfile

here = Path(__file__).resolve().parent
root = here.parents[3]
sys.path.insert(0, str(here.parent/"edge-bench"))
from bench import check, controls, reference, sha


def compile_and_run():
    exe = root/".lake/build/bin/protagonist.exe"
    check(sha(exe.read_bytes()) == "8edf66f5b7131a7595deb9fecb9d89b143eb376ecbfaf76179f8aafde56997f7",
          "候选版本变化")
    rsp = exe.with_suffix(".exe.rsp").read_text().splitlines()
    check("Main.c.o" in rsp[0] and sum("Main.c.o" in line for line in rsp)==1, "入口")
    with tempfile.TemporaryDirectory(dir=root/".lake") as folder:
        tmp = Path(folder)
        p = tmp/"probe.exe"
        (tmp/"probe.rsp").write_text("\n".join(rsp[1:])+"\n")
        sp.run(["lake","-f","protagonist.toml","env","lean","-c",tmp/"Profile.c",
                here/"Profile.lean"],cwd=root,check=True)
        sp.run(["leanc","-O2","-o",p,tmp/"Profile.c",here.parent/"edge-cost/Heap.c",
                "@"+str(tmp/"probe.rsp")],cwd=root,check=True)
        qs = controls()[1]
        result = sp.run([p],input=b"".join(qs),capture_output=True,timeout=180,check=True)
        check(result.stdout=="".join(reference()[1]["lines"]).encode(), "完整回复")
        return result.stderr.decode().splitlines()


def summarize(lines):
    head, *records, end = lines
    check(head.startswith("page ") and end.startswith("rest "), "头尾")
    bare, base, delta, tickets = map(int,head.split()[1:])
    check((base,delta,tickets) == (0,7217,7217) and len(records)==tickets, "表大小")
    keys, paths, rest = map(int,end.split()[1:])
    normal = [int(v.split()[1]) for v in records if v.startswith("norm ")]
    execs = [list(map(int,v.split()[1:])) for v in records if v.startswith("exec ")]
    check(len(normal)==729 and len(execs)==6488, "调用数量")
    names = "fields tail values pairs row pc events log shell".split()
    totals = dict(zip(names,map(sum,zip(*execs,strict=True)),strict=True))
    check(all(0 <= r[1] <= r[0] for r in execs), "后缀")
    extra = sum(totals[k] for k in names[2:])+sum(normal)+keys+paths+rest
    old = json.loads((here.parent/"bucket-cost/evidence.json").read_bytes())["audit"][1]["heap"]
    print("bare",bare,"norm",sum(normal),"keys",keys,"paths",paths,"rest",rest)
    print("exec",totals,"additional",extra)
    print("tail rows",sum(r[1]>0 for r in execs),"at least half",sum(2*r[1]>=r[0] for r in execs))
    check(bare == old["bare"] and extra == sum(old.values())-bare, "总字节复核")


if __name__ == "__main__":
    summarize(compile_and_run())
