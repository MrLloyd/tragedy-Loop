"""在正式制作原位先比较同观的两条真史，再逐组消去真实事件因素。"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess as sp
from tempfile import TemporaryDirectory
from ReviewFault import HERE,ROOT,EXE,RSP,BUILD,sha,objects,link,require,wrap

NAME = "HospitalCases"
TRAPS = {"Calculus/Machine":["Machine_"+k for k in ("normalize","execute","record","step","replay")],
         "Rules/Casting":["Casting_parse"],"Rules/Flow":["Flow_beginGame"]}
MODULES = list(TRAPS)+["Protagonist/"+k for k in ("Schedule","CastStage","ModuleSupport","ModuleEvents")]
POINTS = [301,311,312,317]


def stamp():
    files = [Path(__file__),HERE/(NAME+".lean"),HERE/"ReviewFault.py",ROOT/"audit/isolated.json",EXE,RSP]
    files += [ROOT/line.strip('"') for line in objects() if ".c.o" in line]
    files += [BUILD/"ir"/(k+".c") for k in MODULES]
    return {f.relative_to(ROOT).as_posix():sha(f) for f in files}


def change(code,m):
    decl = "\nextern int hospital_active, hospital[12];\n"
    if m in TRAPS:
        for sym in TRAPS[m]:
            header, = re.findall(r"LEAN_EXPORT lean_object\* l_Rule_"+sym+r"\([^\n]+\) \{",code)
            code = code.replace(header,header+'\nif (hospital_active) __builtin_trap();')
        return decl+code
    if m=="Protagonist/Schedule":
        return wrap(code + """
extern int printf(const char*,...);
int hospital_active, hospital[12];\n""","Session_candidate",r"""
if (hospital_active) __builtin_trap();
hospital_active = 1;
for (int i=0;i<12;i++) hospital[i]=0;
lean_object* out=review_Session_candidate(x_1,x_2,x_3,x_4,x_5);
hospital_active = 0;
printf("HOSP ");
for (int i=0;i<12;i++) printf("%d%c",hospital[i],i==11?'\n':' ');
return out;""")
    if m=="Protagonist/CastStage":
        # 只标记 select 中 guard 通过后的原 Json 物化。两个分支区分闭包是否独占。
        part, = re.findall(r"LEAN_EXPORT lean_object\* l_Joint_CastStage_select\([^\n]+\) \{.*?(?=LEAN_EXPORT)",code,re.S)
        keys = re.findall(r"x_\d+ = lean_apply_1\([^\n]+\);",part)
        require(len(keys)==2 and part.count("lean_apply_2(")==2,"制作选择布局变化")
        fresh=part
        for k in keys:
            fresh=fresh.replace(k,'if (hospital_active) ++hospital[0];\n'+k)
        return decl+code.replace(part,fresh)
    if m=="Protagonist/ModuleSupport":
        return wrap(decl+code,"ModuleSupport_Context_keep",r"""
if (hospital_active) {
    ++hospital[1];
    hospital[2]=0;
    for (lean_object *p=x_5;!lean_is_scalar(p);p=lean_ctor_get(p,1)) ++hospital[2];
    hospital[3]=!lean_is_scalar(x_6);
    hospital[4]=!lean_is_scalar(x_7);
}
uint8_t out=review_ModuleSupport_Context_keep(x_1,x_2,x_3,x_4,x_5,x_6,x_7,x_8);
if (hospital_active && !out) ++hospital[5];
return out;""")
    if m=="Protagonist/ModuleEvents":
        # 所有删表都发生在既有 eventRows 构造以后，进入正式 Network 之前。
        return wrap(decl+code+r"""
extern char* strstr(const char*,const char*);
extern int strcmp(const char*,const char*);
static lean_object* hospital_filter(lean_object *xs, const char *omit) {
    if (lean_is_scalar(xs)) return lean_box(0);
    lean_object *f=lean_ctor_get(xs,0);
    const char *why=lean_string_cstr(lean_ctor_get(f,0));
    const char *group = strstr(why,"/311/") ? "311" : strstr(why,"/312/") ? "312" :
        strstr(why,"/317/") ? "317" : (strstr(why,"/公告") || strstr(why,"/通过/")) ? "301" : 0;
    if (!group) __builtin_trap();
    ++hospital[!strcmp(group,"301") ? 6 : !strcmp(group,"311") ? 7 : !strcmp(group,"312") ? 8 : 9];
    lean_object *tail=hospital_filter(lean_ctor_get(xs,1),omit);
    if (omit && !strcmp(omit,group)) { ++hospital[10]; return tail; }
    lean_object *out=lean_alloc_ctor(1,2,0);
    lean_inc(f);
    lean_ctor_set(out,0,f);
    lean_ctor_set(out,1,tail);
    return out;
}
""","ModuleSupport_eventRows",r"""
lean_object *xs=review_ModuleSupport_eventRows(x_1,x_2);
if (!hospital_active) return xs;
++hospital[11];
lean_object *out=hospital_filter(xs,getenv("REVIEW_DROP"));
lean_dec(xs);
return out;""")
    raise ValueError(m)


def probe(td):
    lines=objects()
    for m in MODULES:
        src=td/(m.split("/")[-1]+".c")
        src.write_text(change((BUILD/"ir"/(m+".c")).read_text(encoding="utf8"),m),encoding="utf8")
        obj=src.with_suffix(".o")
        sp.run(["leanc","-O2","-c",src,"-o",obj],cwd=ROOT,check=True)
        i, = [i for i,x in enumerate(lines) if ("/"+m+".c.o") in x.replace("\\\\","/").replace("\\","/")]
        lines[i]='"'+obj.as_posix()+'"'
    rsp=td/"probe.rsp"
    rsp.write_text("\n".join(lines)+"\n",encoding="utf8")
    out=td/"probe.exe"
    sp.run(["leanc","-O2","-o",out,td/(NAME+".c"),"@"+str(rsp)],cwd=ROOT,check=True)
    return out


def call(exe,points,omit,quick):
    env={k:v for k,v in os.environ.items() if not k.startswith("REVIEW_")}
    if omit:
        env["REVIEW_DROP"]=str(omit)
    p=sp.run([exe,*map(str,points)]+(["quick"] if quick else []),cwd=ROOT,env=env,
             stdout=sp.PIPE,stderr=sp.PIPE,timeout=480)
    require(p.returncode==0,(p.returncode,p.stderr[-600:],p.stdout[-500:]))
    data=[json.loads(row) for row in p.stdout.splitlines() if not row.startswith(b"HOSP ")]
    log=[list(map(int,row.split()[1:])) for row in p.stdout.splitlines() if row.startswith(b"HOSP ")]
    require(len(log)==4*len(data) if exe.name=="probe.exe" else not log,("探针次数",len(log)))
    seats=["joint"] if quick else ["0","1","2","joint"]
    require([(x["node"],x["seat"],x["positive"]) for x in data]==
            [(pt,a,v) for pt in points for a in seats for v in [True,False]],"组合缺失")
    for i,x in enumerate(data):
        idx=x["index"]
        require(idx==x["panel"]+x["panels"]*x["offset"] and 0<=x["panel"]<x["panels"] and
                x["H"]==3*idx and x["F"]==3*(idx*(idx+1)//2+idx)+1,("原位错位",x))
        keep=x["positive"] or omit==x["node"]
        require(x["before"]==[True,True] and x["after"]==[keep,keep],("选择差异",omit,x))
        if not x["positive"]:
            require(x["forcedPoints"][0]==x["counterPoint"] and
                    x["conflictingDelta"]!=x["expectedDelta"],("真史未分离",x))
        if not log:
            continue
        a,b,c,d=log[4*i:4*i+4]
        require(a==b and c==d,("H/F 调用差异",x,a,b,c,d))
        for yes,v in ((True,a),(keep,c)):
            require(len(v)==12 and v[0]==int(yes) and v[1]>0 and v[5]==int(not yes),
                    ("物化时机",x,v))
            require(not v[9] or x["node"]==317,("BTX 不应有 317",x,v))
            require(not v[10] or omit,"未要求禁用")
        require(c[6+POINTS.index(x["node"])]>0 and c[11]>0,("缺目标因子",x,c))
        if not keep:
            depth={301:[1,1,0],311:[2,1,1],312:[1,0,0],317:[0,0,0]}
            require(c[2:5]==depth[x["node"]],("最早拒绝位置",x,c))
        if omit==x["node"]:
            require(c[10]>0,("未删除关系",x,c))
    return data,log


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--out",type=Path)
    parser.add_argument("--quick",action="store_true",help="只预演联合席，不存验收")
    opts=parser.parse_args()
    require(not (opts.quick and opts.out),"预演禁止保存")
    before=stamp()
    with TemporaryDirectory(dir=HERE) as tmp:
        td=Path(tmp)
        clean,_=call(link(td,NAME,False),POINTS,None,opts.quick)
        print("原计划 H/F 对照",len(clean),flush=True)
        exe=probe(td)
        got,counts=call(exe,POINTS,None,opts.quick)
        require(clean==got,"探针改变结果")
        print("未禁用时一致",len(counts),flush=True)
        variants={}
        for node in POINTS:
            # 317 同时在全部 BTX 对照组中停用，必须不改变其制作选择。
            pts=POINTS if node==317 else [node]
            rows,log=call(exe,pts,node,opts.quick)
            expected=[dict(x,after=[True,True]) if node==x["node"] else x for x in clean if x["node"] in pts]
            require(rows==expected,("禁用差异",node))
            variants[node]=dict(after=[x["after"] for x in rows],calls=log)
            print("禁用",node,"检出对照",sum(not x["positive"] and x["node"]==node for x in rows),flush=True)
    require(before==stamp(),"运行时对象漂移")
    if opts.out:
        report=dict(executable=sha(EXE),manifest=hashlib.sha256(json.dumps(before,sort_keys=True).encode()).hexdigest(),
            original=clean,probeEqual=True,calls=counts,
            callOrder=["beforeH","beforeF","afterH","afterF"],
            columns=["materialized","keepCalls","lastAssigned","lastCalendar","lastExtras","denied",
                     "301","311","312","317","omitted","eventRows"],
            noForwardDuringSelection=True,disabled=variants)
        with opts.out.open("x",encoding="utf8") as f:
            json.dump(report,f,ensure_ascii=False,separators=(",",":"))


if __name__=="__main__":
    main()
