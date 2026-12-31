"""用第 138 步后的 LL 原父验证多值域先行消元，并隔离双故障。"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess as sp
from tempfile import TemporaryDirectory
from ReviewFault import HERE,ROOT,EXE,RSP,BUILD,sha,objects,link,require,wrap
from IntervalCases import NAMES,observe

NAME = "ChoiceIntervalCases"
BEFORE = HERE / (NAME + "-before.json")
SAMPLE = HERE.parent / "choice-events.jsonl"

# 只测试错误假设。将联合条件误作各个单席删零之后分别存在原值，
# 各单席仍执行同版真实条件。第二处故障则不检查多值域。
SPLIT = """
namespace Audit.ChoiceInterval
open Joint Rule
@[export challenge_each_seat] def separately (h : Target) (p : Interval.Cut)
    (a : Interval.Input) (d : Rule.Space.Domain V) : Bool :=
  h.zipIdx.all fun (v,i) =>
    let t := [{v with counts := v.counts.filter (· != 0)}]
    let q := {p with groups := ((groupColumn p.groups i).filter (· != 0)).map (fun n => [n])}
    Interval.scan d (Interval.consistent t q a (Interval.remainder t q)) 0 d.card
end Audit.ChoiceInterval
"""


def stamp():
    files = [EXE,RSP,SAMPLE,Path(__file__),HERE/"IntervalCases.py",HERE/"ReviewFault.py",
             HERE/(NAME+".lean"),BEFORE]
    files += [ROOT/line.strip('"') for line in objects() if ".c.o" in line]
    files += [BUILD/"ir"/(m+".c") for m in NAMES]
    return {f.relative_to(ROOT).as_posix():sha(f) for f in files}


def probe(td):
    source = td/(NAME+".lean")
    source.write_text((HERE/source.name).read_text(encoding="utf8")+SPLIT,encoding="utf8")
    test = td/"ProbeMain.c"
    sp.run(["lean","-R",td,"-c",test,source],cwd=ROOT,check=True,
           env=dict(os.environ,LEAN_PATH=str(BUILD/"lib/lean")))
    require("LEAN_EXPORT uint8_t challenge_each_seat(" in test.read_text(encoding="utf8"),
            "单席错分探针签名")
    lines = objects()
    for m in NAMES:
        c = td/(m.split("/")[-1]+".c")
        code = (BUILD/"ir"/(m+".c")).read_text(encoding="utf8")
        if m == "Protagonist/Interval":
            old = "x_5 = l_Joint_Interval_anyChoice(x_1, x_2, x_3, x_4);\nx_6 = lean_box(x_5);"
            new = "x_6 = l_Joint_Interval_anyChoice(x_1, x_2, x_3, x_4, x_5);\nx_7 = lean_box(x_6);"
            chain = new in code
            key = new if chain else old
            require(key in code,"anyChoice 参数所有权改变")
            body = """
extern unsigned long checking_interval;
extern int putchar(int);
extern uint8_t challenge_each_seat(lean_object*,lean_object*,lean_object*,lean_object*);
static unsigned depth;
if (!checking_interval) __builtin_trap();
if (depth) return review_Interval_anyChoice(ARGS);
putchar('C');
if (getenv("REVIEW_OPEN")) {
    DROP_NEXT
    lean_dec(x_1); lean_dec(x_2); lean_dec(x_3); lean_dec(x_4);
    return 1;
}
if (getenv("REVIEW_SPLIT")) {
    DROP_NEXT
    return challenge_each_seat(x_1,x_2,x_3,x_4);
}
++depth;
uint8_t out=review_Interval_anyChoice(ARGS);
--depth;
return out;"""
            args = "x_1,x_2,x_3,x_4" + (",x_5" if chain else "")
            code = wrap(code,"Interval_anyChoice",body.replace("ARGS",args).replace(
                "DROP_NEXT","lean_dec(x_5);" if chain else ""))
        else:
            code = observe(code,m)
        c.write_text(code,encoding="utf8")
        obj = c.with_suffix(".o")
        sp.run(["leanc","-O2","-c",c,"-o",obj],cwd=ROOT,check=True)
        i, = [i for i,x in enumerate(lines) if ("/"+m+".c.o") in x.replace("\\\\","/").replace("\\","/")]
        lines[i] = '"'+obj.as_posix()+'"'
    rsp = td/"probe.rsp"
    rsp.write_text("\n".join(lines)+"\n",encoding="utf8")
    out = td/"probe.exe"
    sp.run(["leanc","-O2","-o",out,test,"@"+str(rsp)],cwd=ROOT,check=True)
    return out


def test(binary,fault=""):
    env = {k:v for k,v in os.environ.items() if not k.startswith("REVIEW_")}
    if fault:
        env["REVIEW_"+fault]="1"
    p = sp.run([binary],cwd=ROOT,env=env,timeout=1800,stdout=sp.PIPE,stderr=sp.PIPE)
    require(p.returncode==0,(p.returncode,p.stderr,p.stdout))
    body = p.stdout.lstrip(b"C")
    data = [json.loads(x) for x in body.splitlines()]
    if binary.name=="probe.exe":
        require(p.stdout==b"C"*(3*sum(not x["stop"] for x in data))+body,
                ("首个多值域调用数",len(p.stdout)-len(body),p.stderr))
    return data


def rowkey(x):
    return (x["line"],x["seat"],x["target"])


def expected(x):
    z,seat,t = rowkey(x)
    all_indices = list(range(7 if z==85 else 49))
    if t=="stop" or t=="missing":
        return [] if seat=="joint" or seat=="0" or (seat=="1" and z==99) else all_indices
    if t=="last":
        i=6
    else:
        i=4
        if seat=="joint" and t!=("order" if z==85 else "together"):
            return []
    if z==85:
        return [i] if seat in ("joint","0") else all_indices
    if seat=="0":
        return list(range(7*i,7*i+7))
    if seat=="1":
        return list(range(i,49,7))
    return [8*i] if seat=="joint" else all_indices


def main():
    a=argparse.ArgumentParser()
    a.add_argument("--out",type=Path)
    opts=a.parse_args()
    start=stamp()
    prior=json.loads(BEFORE.read_bytes())
    require(prior["manifest"]["labels"]==sha(SAMPLE) and prior["source"]==sha(HERE/(NAME+".lean")),
            "补签前后输入或测试主体不同")
    with TemporaryDirectory(dir=HERE) as tmp:
        td=Path(tmp)
        clean=test(link(td,NAME,False))
        require(len(clean)==len({rowkey(x) for x in clean})==42 and
            all(x["selected"]==x["expected"] and x["next"]==expected(x) for x in clean),clean)
        old=prior["observations"]
        require([dict(x,selected=True) for x in clean]==old,"旧样本与新样本未一一对应")
        print("真实原位与组投影通过，差异", [rowkey(x) for x in clean if not x["selected"]],flush=True)
        instrumented=probe(td)
        require(test(instrumented)==clean,"探针改变了结果")
        free=test(instrumented,"OPEN")
        split=test(instrumented,"SPLIT")
        require(free==old,"放过所有多值域未回到旧行为")
        require(split==[dict(x,selected=(x["target"]!="missing")) for x in clean],
                "逐席拆开未能保留冲突组或错收缺失实参")
    require(stamp()==start,"同版对象发生漂移")
    bad=lambda rows:[rowkey(x) for x in rows if x["selected"]!=x["expected"]]
    require(len(bad(free))==6 and len(bad(split))==4,"漏检")
    result=dict(executable=sha(EXE),manifest=hashlib.sha256(json.dumps(start,sort_keys=True).encode()).hexdigest(),
                baseline=sha(BEFORE),observations=clean,probeEqual=True,
                calls=3*sum(not x["stop"] for x in clean),noMachineCallsInsideRemaining=True,
                alwaysOpen=bad(free),independentSeats=bad(split))
    if opts.out:
        with opts.out.open("x",encoding="utf8") as f:
            json.dump(result,f,ensure_ascii=False,indent=1)
            f.write("\n")
    print("提前回传调用",result["calls"],"两种失效检出",len(bad(free)),len(bad(split)))

if __name__=="__main__":
    main()
