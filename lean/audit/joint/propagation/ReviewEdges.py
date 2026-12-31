"""真实 step 与效果筛选的表达级轨迹。只改临时链接副本，保留原始入口、自检与样本。"""
from ReviewFault import (HERE,ROOT,BUILD,EXE,objects,sha,lock,require)
import subprocess as sp
from pathlib import Path
import argparse
from tempfile import TemporaryDirectory
from collections import Counter
import re
import hashlib
import json
import os

SOURCES = ["Calculus/Machine","Calculus/Eval","Protagonist/EffectSupport"]
BASE = BUILD / "ir"


def stamp():
    files = [Path(__file__)] + [BASE / (m+".c") for m in SOURCES]
    state = lock() | {str(f.relative_to(ROOT).as_posix()):sha(f) for f in files}
    return hashlib.sha256(json.dumps(state, sort_keys=True).encode()).hexdigest()


def replace(code, a, b):
    require(code.count(a) == 1, ("未找到唯一插入处", a))
    return code.replace(a,b)


def monitor(code, name, n, typ, phase):
    header, = re.findall(r"LEAN_EXPORT "+typ+" "+name+r"\([^\n]+\) \{", code)
    prefix = typ.replace("\\","")
    call = "review_" + name
    args = ",".join("x_"+str(i+1) for i in range(n))
    return replace(code,header,header.replace(name,call)) + f"""
extern void* review_log(void);
extern int fprintf(void*, const char*, ...);
#define stderr review_log()
extern int review_phase;
{header}
int prev = review_phase;
review_phase = {phase};
fprintf(stderr, ">%d\\n",review_phase);
{prefix} out = {call}({args});
fprintf(stderr,"=%d\\n",{"out" if phase==2 else "lean_obj_tag(out)"});
review_phase = prev;
return out;
}}
"""


def trace(code):
    code = replace(code, "#include <lean/lean.h>", r"""#include <lean/lean.h>
extern void* fopen(const char*, const char*);
extern char* getenv(const char*);
extern int fprintf(void*, const char*, ...);
void* review_log(void) {
    static void* f = 0;
    if (!f) f = fopen(getenv("REVIEWLOG"), "wb");
    return f;
}
#define stderr review_log()
int review_phase = 0;
extern lean_object* review_value(lean_object*);
static void review_pair(lean_object* k, lean_object* v) {
    if (!review_phase) return;
    lean_inc(v);
    lean_object* t = review_value(v);
    fprintf(stderr, "+%s\t%s\n",lean_string_cstr(k),lean_string_cstr(t));
    lean_dec(t);
}
""")
    # 三种编译后的所有权情形。只在实参求值成功后，进入被调式前观察。
    for name,key,val in [(91,83,90),(110,83,109),(131,123,129)]:
        old = f"x_{name} = l_Rule_locate(x_{key}, x_1);"
        code = replace(code,old,f"review_pair(x_{key},x_{val});\n" + old)
    read = "x_15 = l_Rule_readAt(x_2, x_13, x_14);"
    return replace(code, read, r"""if (review_phase) fprintf(stderr,"-%d/%s\n",x_13,lean_string_cstr(x_14));
""" + read)


def make(td):
    lines = objects()
    for m in SOURCES:
        code = (BASE / (m+".c")).read_text(encoding="utf8")
        if m == SOURCES[0]:
            code = monitor(code, "l_Rule_Machine_step",3,r"lean_object\*",1)
        elif m == SOURCES[1]:
            code = trace(code)
        else:
            code = monitor(code,"l_Joint_EffectSupport_keep",4,"uint8_t",2)
        src = td / (m.split("/")[-1]+".c")
        src.write_text(code,encoding="utf8")
        obj = src.with_suffix(".o")
        sp.run(["leanc","-O2","-c",src,"-o",obj],cwd=ROOT,check=True)
        i, = [i for i,row in enumerate(lines) if ("/"+m+".c.o") in row.replace("\\\\","/").replace("\\","/")]
        lines[i] = '"' + obj.as_posix() + '"'
    raw = (HERE / "ReviewPath.lean").read_text("utf8")
    raw = replace(raw, "structure Counts where", """@[export review_value]
def reviewValue (v : V) := (toJson v).compress

structure Counts where
  data : List (Nat × Nat × String × List V × List String) := []""")
    raw = replace(raw, "count := {count with edges :=", """let changed := (s.now.map Prod.fst).filter (fun k => s.now.lookup k != t.now.lookup k)
      let row := (i+1,Round.program.nodes.idxOf n.node,reprStr l.mode,l.values,changed)
      count := {count with data := row :: count.data, edges :=""")
    lc = td/"ReviewEdges.lean"
    lc.write_text(raw,encoding="utf8")
    rsp = td/"ReviewEdges.rsp"
    rsp.write_text("\n".join(lines)+"\n",encoding="utf8")
    sp.run(["lean","-R",td,"-c",lc.with_suffix(".c"),lc],cwd=ROOT,check=True,
           env=dict(os.environ, LEAN_PATH=str(BUILD/"lib/lean")))
    exe = lc.with_suffix(".exe")
    sp.run(["leanc","-O2","-o",exe,lc.with_suffix(".c"),"@"+str(rsp)],cwd=ROOT,check=True)
    return exe


def records(log):
    steps = []
    stack = []
    for r in log:
        p = r[:1]
        x = r[1:].rstrip(b"\r\n").decode()
        if p == b">":
            require(not stack, ("非独立观测",x))
            stack.append([int(x),[]])
        elif p == b"=":
            phase,events = stack.pop()
            if phase == 1:
                require(int(x)==1, "原始步错误")
                steps.append([events,[]])
            else:
                steps[-1][1].append((int(x),events))
        elif p == b"+":
            k,v = x.split("\t")
            stack[-1][1].append((k,v))
        elif p == b"-":
            stack[-1][1].append(x)
        else:
            raise RuntimeError(r[:200])
    require(not stack, "采样中止")
    return [s for s in steps if s[1]]


def index():
    d = {}
    def intern(x):
        return d.setdefault(x,len(d))
    return d,intern


def main():
    a = argparse.ArgumentParser()
    a.add_argument("--out",type=Path)
    opts = a.parse_args()
    old = stamp()
    gold = json.loads((HERE / "ReviewFault.json").read_bytes())
    edges = {}
    terms, intern = index()
    calls = Counter()
    with TemporaryDirectory(dir=HERE) as tmp:
        td = Path(tmp)
        binary = make(td)
        for sample in gold["paths"]:
            m = sample["module"]
            z = td / "read.log"
            result = sp.check_output([binary,m],cwd=ROOT,env=dict(os.environ,REVIEWLOG=str(z)),timeout=240)
            r = json.loads(result)
            data = r["ok"].pop("data")[::-1]
            require(r==sample,(m,"轨迹与原审计不同"))
            with z.open("rb") as f:
                seen = records(f)
            edges[m] = []
            for (i,(node,(mode,(values,changed)))),(full,keeps) in zip(data,seen,strict=True):
                eff = keeps[0][1]
                require(all(events==eff for _,events in keeps), (m,i,"效果式受目标改变"))
                require(sum(x for x,_ in keeps)==4, (m,i,"四权限"))
                require(not (Counter(eff)-Counter(full)), (m,i,"提前式实参与实际步不合"))
                # 统计按实参及读字段留重。并另检整个提前序列是该步求值序列的子序列。
                source = iter(full)
                require(all(x in source for x in eff),(m,i,"提前式求值顺序"))
                calls.update(full=len(full),eff=len(eff))
                edges[m].append([i,node,mode,values,changed,len(keeps)-4,
                                 [intern(x) for x in full],[intern(x) for x in eff]])
            print(m,len(data),"条",len(terms),"种读值及实参",flush=True)
    require(old==stamp(),"构建对象变化")
    table = [x if type(x)==str else [x[0],json.loads(x[1])] for x in terms]
    out = dict(executable=sha(EXE),manifest=old,index=table,edges=edges)
    if opts.out:
        with opts.out.open("x",encoding="utf8") as f:
            json.dump(out,f,ensure_ascii=False,separators=(",",":"))
            f.write("\n")
    print(sum(map(len,edges.values())),dict(calls))

if __name__ == "__main__":
    main()
