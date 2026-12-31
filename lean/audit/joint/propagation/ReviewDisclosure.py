"""逐句重放 203 的三例，在同一修订前后分别核对所有四种授权。"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess as sp
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
NAME = "ReviewDisclosure"


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def objects(root):
    rsp = root/".lake/build/bin/protagonist.exe.rsp"
    lines = rsp.read_text(encoding="utf8").splitlines()
    if "Main.c.o" not in lines.pop(0):
        raise ValueError("入口发生变化")
    return lines


def stamp(root):
    exe = root/".lake/build/bin/protagonist.exe"
    sources = ["ModulePanel", "ModuleIdentity", "ModuleSupport", "CastStage", "Schedule"]
    return {"protagonist":sha(exe), "rsp":sha(exe.with_suffix(".exe.rsp")),
            "source":{f:sha(root/("Protagonist/"+f+".lean")) for f in sources},
            "witness":{k:sha(HERE/(NAME+"."+k)) for k in ("json","lean","py")},
            "objects":{(root/f.strip('"')).relative_to(root).as_posix():sha(root/f.strip('"'))
                       for f in objects(root) if ".c.o" in f}}


def link(root, dest):
    c, exe, rsp = [dest/(NAME+s) for s in (".c",".exe",".rsp")]
    rsp.write_text("\n".join(objects(root))+"\n",encoding="utf8")
    sp.run(["lean","-R",HERE,"-c",c,HERE/(NAME+".lean")],cwd=root,check=True,
           env=dict(os.environ,LEAN_PATH=str(root/".lake/build/lib/lean")))
    sp.run(["leanc","-O2","-o",exe,c,"@"+str(rsp)],cwd=root,check=True)
    return exe


def verify(w, forward):
    raw = "".join(json.dumps(r,ensure_ascii=False,separators=(",",":"))+"\n"
                  for r in w["requests"]).encode("utf8")
    if hashlib.sha256(raw).hexdigest() != w["sha256"]:
        raise ValueError("请求变动")
    data = sp.check_output([forward],input=raw)
    a,b,c = [json.loads(x)["ok"] for x in data.splitlines()]
    log = c["log"]
    if not (a["id"] == 0 and b["labels"] == w["expanded"] and
            log[140]["messages"] == w["messages"] and
            log[139]["after"]["tokens"] == w["before"] and
            log[140]["after"]["tokens"] == w["after"]):
        raise ValueError("正向重放差异")
    return hashlib.sha256(data).hexdigest()


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--before",type=Path,help="旧版同目录结构的 Lean 工程")
    parser.add_argument("--forward",type=Path,required=True)
    parser.add_argument("--out",type=Path)
    parser.add_argument("--quick",action="store_true")
    args = parser.parse_args()
    root = args.before.resolve() if args.before else ROOT
    lock = stamp(root)
    if args.before and lock["protagonist"] != "0112f84ca6b1bdbd1ff600a3bc424419f24dde4683e8d48df3c252842eb264cd":
        raise ValueError("失效旧版的入口摘要不符")
    if args.quick and args.out:
        raise ValueError("预演不保存")
    rows = json.loads((HERE/(NAME+".json")).read_bytes())
    validated = {r["name"]:verify(r,args.forward) for r in rows}
    flags = (["old"] if args.before else []) + (["quick"] if args.quick else [])
    with TemporaryDirectory(dir=HERE) as td:
        exe = link(root,Path(td))
        out = sp.check_output([exe]+flags,cwd=ROOT)
    cases = [json.loads(x) for x in out.splitlines()]
    seats = ["joint"] if args.quick else ["0","1","2","joint"]
    if [(c["name"],c["seat"]) for c in cases] != [(n,a) for n in ["actor","plain","other"] for a in seats]:
        raise ValueError("缺失授权场景")
    for c in cases:
        i = c["index"]
        if not (len(c["tests"])==11 and i==c["panel"]+c["width"]*c["offset"] and
                c["H"]==3*i and c["F"]==3*(i*(i+1)//2+i)+1):
            raise ValueError("原址不一致")
        print(c["name"], c["seat"], i, c["tests"]["actual"], c["tests"]["forged"])
    if lock!=stamp(root):
        raise ValueError("验收中对象发生变化")
    if args.out:
        result=dict(checked=lock,forward=sha(args.forward),replies=validated,cases=cases)
        with args.out.open("x",encoding="utf8") as f:
            json.dump(result,f,ensure_ascii=False,indent=2)
            f.write("\n")


if __name__ == "__main__":
    main()
