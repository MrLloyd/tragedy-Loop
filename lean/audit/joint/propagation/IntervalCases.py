"""确定段的独立对照与插桩。只在临时目录重编审计入口和三份观测副本。"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess as sp
from tempfile import TemporaryDirectory
from ReviewFault import HERE,ROOT,EXE,RSP,BUILD,sha,objects,link,require,wrap

NAMES = ["Calculus/Machine","Protagonist/Frontier","Protagonist/Interval"]


def lock():
    files = [EXE,RSP,Path(__file__),HERE/"IntervalCases.lean",ROOT/"tests/configs.json"]
    files += [ROOT/line.strip('"') for line in objects() if ".c.o" in line]
    files += [BUILD/"ir"/(m+".c") for m in NAMES]
    return {str(f.relative_to(ROOT).as_posix()):sha(f) for f in files}


def observe(code,m):
    if m=="Calculus/Machine":
        # 筛查余域内不得调用真实 step、normalize、execute 或 record。
        code = "extern unsigned long checking_interval;\n" + code
        for name in ("normalize","execute","record","step"):
            header, = re.findall(r"LEAN_EXPORT lean_object\* l_Rule_Machine_"+name+r"\([^\n]+\) \{",code)
            code = code.replace(header,header+'\nif (checking_interval) __builtin_trap();')
        return code
    if m=="Protagonist/Frontier":
        return wrap(code + "\nunsigned long checking_interval = 0;\n", "Frontier_remaining", """
++checking_interval;
lean_object* out = review_Frontier_remaining(x_1,x_2,x_3,x_4,x_5);
--checking_interval;
return out;""")
    if "LEAN_EXPORT lean_object* l_Joint_Interval_keep(" in code:
        return wrap(code,"Interval_keep","""
extern unsigned long checking_interval;
lean_object* ok = review_Interval_keep(x_1,x_2,x_3,x_4);
if (checking_interval && getenv("REVIEW_INTERVAL_OPEN")) {
    lean_dec(ok);
    return lean_box(1);
}
return ok;""")
    require("LEAN_EXPORT uint8_t l_Joint_Interval_keep(" in code, "Interval.keep 返回类型改变")
    return wrap(code,"Interval_keep","""
extern unsigned long checking_interval;
uint8_t ok = review_Interval_keep(x_1,x_2,x_3,x_4);
return checking_interval && getenv("REVIEW_INTERVAL_OPEN") ? 1 : ok;""")


def changed(td):
    lines = objects()
    for m in NAMES:
        c = td/(m.split("/")[-1]+".c")
        code = observe((BUILD/"ir"/(m+".c")).read_text(encoding="utf8"),m)
        c.write_text(code,encoding="utf8")
        obj = c.with_suffix(".o")
        sp.run(["leanc","-O2","-c",c,"-o",obj],cwd=ROOT,check=True)
        i, = [i for i,x in enumerate(lines) if ("/"+m+".c.o") in x.replace("\\\\","/").replace("\\","/")]
        lines[i] = '"'+obj.as_posix()+'"'
    rsp = td/"probe.rsp"
    rsp.write_text("\n".join(lines)+"\n",encoding="utf8")
    out = td/"probe.exe"
    sp.run(["leanc","-O2","-o",out,td/"IntervalCases.c","@"+str(rsp)],cwd=ROOT,check=True)
    return out


def test(binary,disable):
    env = {k:v for k,v in os.environ.items() if not k.startswith("REVIEW_")}
    if disable:
        env["REVIEW_INTERVAL_OPEN"] = "1"
    p = sp.run([binary],cwd=ROOT,env=env,timeout=240,stdout=sp.PIPE,stderr=sp.PIPE)
    failed = "跨步排除、保留或换版恢复差异".encode()
    require((p.returncode==0 and not disable) or
            (disable and p.returncode!=0 and failed in p.stderr), (p.returncode,p.stderr,p.stdout))
    data = [json.loads(x) for x in p.stdout.splitlines()]
    require([x["audience"] for x in data]==["0","1","2","joint"],data)
    all_four = [1,2,3,4]
    for x in data:
        require(x["passed"] != disable and x["quiet"]==all_four and
                x["exit"]==([0]+all_four if disable else [0]) and
                x["gains"]==([all_four]*4 if disable else [[1],[2],[3],[4]]) and
                x["states"]==[5,6,6 if disable else 2], x)
    return data


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--out",type=Path)
    opts = parser.parse_args()
    start = lock()
    with TemporaryDirectory(dir=HERE) as td:
        td = Path(td)
        clean = test(link(td,"IntervalCases",False),False)
        print("原对象通过",clean[0],flush=True)
        probe = changed(td)
        require(test(probe,False)==clean,"探针改变结果")
        bad = test(probe,True)
        print("仅将后段守卫结果改为保留，四权限均检出",bad[0])
    require(start==lock(),"构建变化")
    digest = hashlib.sha256(json.dumps(start,sort_keys=True).encode()).hexdigest()
    report = dict(executable=sha(EXE),manifest=digest,production=clean,
                  probeEqual=True,noMachineCallsInsideRemaining=True,disabled=bad)
    if opts.out:
        with opts.out.open("x",encoding="utf8") as f:
            json.dump(report,f,ensure_ascii=False,indent=2)
            f.write("\n")

if __name__=="__main__":
    main()
