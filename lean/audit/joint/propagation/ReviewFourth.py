"""第四层反例和第六步边界。用实际对象，验收主体独立链接。"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess as sp
from tempfile import TemporaryDirectory
from ReviewFault import EXE,ROOT,HERE,BUILD,lock,objects,require,sha

NAMES = ["ReviewPruning","HistoryMeter","ReviewContinuation"]
ACTUAL = {k:(HERE.parent if k=="HistoryMeter" else HERE)/(k+".lean") for k in NAMES}


def snapshot():
    items=[*ACTUAL.values(),Path(__file__),HERE/"BoundedInputs.jsonl",
           *(HERE.parent/"fixtures"/f for f in ["same.json","cross.json"])]
    return lock() | {p.relative_to(ROOT).as_posix():sha(p) for p in items}


def test(dest,name):
    origin=ACTUAL[name]
    response=dest/"review.rsp"
    response.write_text("\n".join(objects())+"\n",encoding="utf8")
    src=dest/(name+".c")
    binary=dest/(name+".exe")
    sp.run(["lean","-R",origin.parent,"-c",src,origin],cwd=ROOT,check=True,
           env=dict(os.environ,LEAN_PATH=str(BUILD/"lib/lean")))
    sp.run(["leanc","-O2","-o",binary,src,"@"+str(response)],cwd=ROOT,check=True)
    result=sp.check_output([binary],cwd=ROOT,timeout=900).decode().splitlines()
    print(*result,sep="\n",flush=True)
    return dict(source=sha(origin),binary=sha(binary),results=result)


if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("--out",type=Path,required=True)
    parser.add_argument("--case",choices=NAMES,action="append")
    opts=parser.parse_args()
    state=snapshot()
    manifest=hashlib.sha256(json.dumps(state,sort_keys=True).encode()).hexdigest()
    with TemporaryDirectory(dir=HERE) as td:
        entries={k:test(Path(td),k) for k in opts.case or NAMES}
    require(snapshot()==state,"受测对象或输入变化")
    with opts.out.open("x",encoding="utf8") as h:
        json.dump(dict(executable=sha(EXE),manifest=manifest,entries=entries),h,ensure_ascii=False,indent=2)
        h.write("\n")
