"""E788 正式域与局部声明取证。只在验收目录下的临时链接副本跟踪原步与效果式。"""
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import json
import os
import subprocess as sp
import sys
from tempfile import TemporaryDirectory
from BoundedE788 import EXPECTED
from ReviewEdges import (HERE,ROOT,BUILD,EXE,BASE,SOURCES,sha,stamp,objects,replace,monitor,
                         trace,records,require,index)

NAME = "BoundedUseTrace"
INPUT = HERE/"BoundedInputs.jsonl"


def snapshot():
    files = ["ActionMatrix.lean", NAME+".lean", NAME+".py", "BoundedE788.py",
             INPUT.name, "ReviewFault.py", "ReviewIndex-e788.json"]
    return {"reviewStamp":stamp(), **{name:sha(HERE/name) for name in files}}


def build(dir):
    shared = dir/(NAME+".lean")
    helper = (HERE/"ActionMatrix.lean").read_text("utf8").partition("\ndef main ")[0]
    raw = (HERE/(NAME+".lean")).read_text("utf8")
    body = replace(raw, "import audit.joint.propagation.ActionMatrix",
                   replace(helper,"import Protagonist.Action",""))
    shared.write_text(body, encoding="utf8")
    c = shared.with_suffix(".c")
    sp.run(["lean","-R",dir,"-c",c,shared],cwd=ROOT,check=True,
           env=dict(os.environ, LEAN_PATH=str(BUILD/"lib/lean")))
    lines = objects()

    def make(name):
        exe = dir/(name+".exe")
        rsp = dir/(name+".rsp")
        rsp.write_text("\n".join(lines)+"\n",encoding="utf8")
        sp.run(["leanc","-O2","-o",exe,c,"@"+str(rsp)],cwd=ROOT,check=True)
        return exe

    plain = make("plain")
    for m in SOURCES:
        code = (BASE/(m+".c")).read_text(encoding="utf8")
        if m == "Calculus/Machine":
            code = monitor(code,"l_Rule_Machine_step",3,r"lean_object\*",1)
        elif m == "Calculus/Eval":
            code = trace(code)
        elif m == "Protagonist/EffectSupport":
            code = monitor(code,"l_Joint_EffectSupport_keep",4,"uint8_t",2)
        else:
            raise ValueError(m)
        src = dir/(m.split("/")[-1]+".c")
        src.write_text(code,encoding="utf8")
        obj = src.with_suffix(".o")
        sp.run(["leanc","-O2","-c",src,"-o",obj],cwd=ROOT,check=True)
        i, = [i for i,row in enumerate(lines) if ("/"+m+".c.o") in row.replace("\\\\","/").replace("\\","/")]
        lines[i] = '"' + obj.as_posix() + '"'
    return plain,make("traced")


def run(dest):
    before = snapshot()
    require(sha(EXE)==EXPECTED, "非 E788")
    require(not dest.exists(),dest)
    actual = {j["name"]:(j["config"]["m"],len(j["labels"]))
              for j in map(json.loads, INPUT.read_bytes().splitlines())}
    mods = [j["m"] for j in json.loads((ROOT/"tests/configs.json").read_bytes())]
    require(len(set(mods))==len(mods)==9 and len(actual)==27, (mods,len(actual)))
    terms,intern = index()
    access, edges = {},{}
    with TemporaryDirectory(dir=HERE,prefix="BoundedUse") as name:
        td = Path(name)
        plain, observed = build(td)

        def capture(mode):
            log = td/(mode+".log")
            a = sp.check_output([plain,mode],cwd=ROOT)
            b = sp.check_output([observed,mode],cwd=ROOT,env=dict(os.environ, REVIEWLOG=str(log)))
            require(a==b,(mode,"加观测前后差异"))
            return a.splitlines(),log

        with ThreadPoolExecutor(max_workers=1) as pool:
            for m,(data,log) in zip(["actual"]+mods,pool.map(capture,["actual"]+mods),strict=True):
                with log.open("rb") as f:
                    seen = records(f)
                log.unlink()
                for line,(full,keeps) in zip(data,seen,strict=True):
                    key,([ok],(pt,(node,(mode,(values,(fields,deny)))))) = json.loads(line)
                    if m=="actual":
                        info = {"module":actual[key][0],"kind":"实录"}
                    else:
                        require(not ok and key.startswith(m+"/K."),key)
                        info = {"module":m,"kind":"局部"}
                    group = access.setdefault(key,dict(info,audit=[],points=[]))
                    group["audit"].append(ok)
                    group["points"].append(pt)
                    rows = edges.setdefault(key,[])
                    i = len(rows)+1
                    eff = keeps[0][1]
                    require(all(events==eff for _,events in keeps),(key,i,"条件分歧"))
                    require(len(keeps)==4+deny and sum(x for x,_ in keeps)==4,(key,i,"四权限"))
                    origin = iter(full)
                    require(all(x in origin for x in eff) and not Counter(eff)-Counter(full),
                            (key,i,"效果式超出正式读值或实参顺序变化"))
                    rows.append([i,node,mode,values,fields,deny,
                                 [intern(x) for x in full],[intern(x) for x in eff]])
                print(m,len(data),"步",len(terms),"种读值、实参及视图",flush=True)
    for k,(_,n) in actual.items():
        require(len(edges[k])==n,k)
    keys = [{k.split("/",1)[1] for k in access if k.startswith(m+"/K.")} for m in mods]
    require(all(len(xs)==46 and xs==keys[0] for xs in keys) and len(access)==27+414,"配置或编号差异")
    require(before==snapshot(),"正式对象或验收证据变化")
    table = [x if type(x)==str else [x[0],json.loads(x[1])] for x in terms]
    with dest.open("x",encoding="utf8") as f:
        json.dump(dict(executable=sha(EXE),manifest=before,access=access,index=table,edges=edges),
                  f,ensure_ascii=False,separators=(",",":"))
        f.write("\n")


if __name__=="__main__":
    run(Path(sys.argv[1]))
