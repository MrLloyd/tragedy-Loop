"""两处分歧。先验正式 LL 原域的所有坐标，再核第 135 步前的实际排除与故障。"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess as sp
from tempfile import TemporaryDirectory
from ReviewFault import HERE,ROOT,EXE,RSP,BUILD,sha,objects,link,require,wrap
from IntervalCases import NAMES,observe

NAME = "ChainIntervalCases"
OLD = HERE/(NAME+"-before.json")
SAMPLE = HERE.parent/"choice-events.jsonl"


def stamp():
    files = [EXE,RSP,SAMPLE,OLD,Path(__file__),HERE/"IntervalCases.py",HERE/"ReviewFault.py",
             HERE/(NAME+".lean")]
    files += [ROOT/line.strip('"') for line in objects() if ".c.o" in line]
    files += [BUILD/"ir"/(m+".c") for m in NAMES]
    return {f.relative_to(ROOT).as_posix():sha(f) for f in files}


def probe(td):
    lines = objects()
    for m in NAMES:
        c = td/(m.split("/")[-1]+".c")
        code = (BUILD/"ir"/(m+".c")).read_text(encoding="utf8")
        if m == "Protagonist/Interval":
            key = "x_6 = l_Joint_Interval_anyChoice(x_1, x_2, x_3, x_4, x_5);\nx_7 = lean_box(x_6);"
            require(key in code,"anyChoice 参数所有权改变")
            code = wrap(code,"Interval_anyChoice","""
extern unsigned long checking_interval;
extern int putchar(int);
static unsigned depth;
if (!checking_interval) return review_Interval_anyChoice(x_1,x_2,x_3,x_4,x_5);
++depth;
putchar(depth==1 ? 'A' : (depth==2 ? 'B' : 'C'));
uint8_t out;
if (depth==2 && getenv("REVIEW_NO_SECOND")) {
    lean_dec(x_1); lean_dec(x_2); lean_dec(x_3); lean_dec(x_4); lean_dec(x_5);
    out=1;
} else {
    out=review_Interval_anyChoice(x_1,x_2,x_3,x_4,x_5);
}
--depth;
return out;""")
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
    sp.run(["leanc","-O2","-o",out,td/(NAME+".c"),"@"+str(rsp)],cwd=ROOT,check=True)
    return out


def call(binary,collapse=False):
    env={k:v for k,v in os.environ.items() if not k.startswith("REVIEW_")}
    if collapse:
        env["REVIEW_NO_SECOND"]="1"
    p=sp.run([binary],cwd=ROOT,env=env,timeout=1800,stdout=sp.PIPE,stderr=sp.PIPE)
    require(p.returncode==0,(p.returncode,p.stderr,p.stdout[:500]))
    body=p.stdout.lstrip(b"ABC")
    log=p.stdout[:len(p.stdout)-len(body)]
    return [json.loads(x) for x in body.splitlines()],{chr(k):log.count(k) for k in b"ABC"}


def indices(x):
    line,seat,t = x["line"],x["seat"],x["target"]
    joint = seat=="joint"
    arity=1 if line==85 else 2
    out=[]
    for j in range(3**arity):
        ids=[j] if arity==1 else [j//3,j%3]
        matches=[]
        for k in range(7**arity):
            targets=[k] if arity==1 else [k//7,k%7]
            if joint:
                demanded={"order":[0],"reverse":[1],"together":[0,1],"stop":[]}[t]
                ok=sorted(ids)==demanded and all(i==4 for i in targets)
            else:
                selected=[v for s,v in zip(ids,targets) if s==int(seat)]
                ok=not selected or (seat!="2" and t!="stop" and selected==[4])
            if ok:
                matches.append(k)
        out.append(matches)
    return out


def validate(data):
    require(len(data)==len({(x["line"],x["seat"],x["target"]) for x in data})==32,"组合缺失")
    require(sum(len(g) for x in data if x["seat"]=="joint" and x["target"]=="order"
                for g in x["fitsAt140"])==1,"顺序原行数")
    for x in data:
        ids=indices(x)
        stop=x["target"]=="stop"
        allow=stop or any(ids)
        require(x["fitsAt140"]==ids and x["expected"]==allow and x["selected"]==allow and
                x["R045"]==[True,True,allow] and x["zero"]==[False,True,stop],x)


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--out",type=Path)
    opts=parser.parse_args()
    start=stamp()
    baseline=json.loads(OLD.read_bytes())
    require(sha(SAMPLE)==baseline["manifest"]["labels"] and sha(HERE/(NAME+".lean"))==baseline["source"],
            "测试主体或输入与旧入口不符")
    with TemporaryDirectory(dir=HERE) as tmp:
        td=Path(tmp)
        clean,_=call(link(td,NAME,False))
        validate(clean)
        require([dict(x,selected=True,zero=[True]*3,R045=[True]*3) for x in clean]==baseline["observations"],
                "前版原始域或预期差异")
        bad=[(x["line"],x["seat"],x["target"]) for x in clean if not x["selected"]]
        require(bad==[(85,"joint","together"),(99,"joint","order"),(99,"joint","reverse")],bad)
        print("LL 462 项与 32 个目标原位通过",bad,flush=True)
        exe=probe(td)
        actual,counts=call(exe)
        require(actual==clean and counts["A"]==24 and counts["B"]>=24,("探针差异",counts))
        print("正式提前联接",counts,flush=True)
        broken,lost=call(exe,True)
        require(broken==[dict(x,selected=True) for x in clean] and lost==dict(A=24,B=24,C=0),
                ("第二处分歧放行未检出",lost))
    require(stamp()==start,"程序或审阅对象漂移")
    result=dict(executable=sha(EXE),manifest=hashlib.sha256(json.dumps(start,sort_keys=True).encode()).hexdigest(),
                baseline=sha(OLD),observations=clean,calls=counts,probeEqual=True,
                noMachineCallsInsideRemaining=True,suppressedSecond=lost,detected=bad)
    if opts.out:
        with opts.out.open("x",encoding="utf8") as f:
            json.dump(result,f,ensure_ascii=False,separators=(",",":"))
            f.write("\n")
    print("两处多值域及第二处失活检出",lost)

if __name__=="__main__":
    main()
