"""对已存超时请求重放，临时链接计时探针，保留正式主入口。"""
import struct, json, re, subprocess, tempfile, sys
from collections import Counter
from pathlib import Path
import trace as t
from path_trials import solve

source = t.HERE/"trials-20261230-145027.jsonl"
out = t.HERE/"timeout_profile.json"
sites = dict(Protocol="request",Schedule="Session_start makePlan Plan_family Session_pick Session_one Session_visit Session_accept Session_finish Session_resume Session_run",
             Initialization="Init_fetch",FrontierRun="Frontier_runPump Frontier_runLeaf Frontier_runEdges",
             Casting="prepare assemble Make_structures Make_loadSlots",Observation="fits exactView",Search="nextRows",
             StepReuse="StepReuse_lookup StepReuse_original",FrontierCut="FrontierCut_choose")
header = r"""
__declspec(dllimport) void* __stdcall GetStdHandle(unsigned int);
__declspec(dllimport) int __stdcall WriteFile(void*,void*,unsigned int,unsigned int*,void*);
static void emit_event(long long x,int n){long long pair[2]={x,n}; unsigned int written; WriteFile(GetStdHandle(-12),pair,16,&written,0);}
__declspec(dllimport) int __stdcall QueryPerformanceCounter(long long*);
__declspec(dllimport) int __stdcall QueryPerformanceFrequency(long long*);
static void tick(int n){
 long long x; QueryPerformanceCounter(&x);
 emit_event(x,n);
}
static void leave_site(int *n){tick(-*n);}
"""
names = ["idle"] + " ".join(sites.values()).split() + ["execute"]

def build(d):
    rsp=t.EXE.with_suffix(".exe.rsp").read_text("utf8").splitlines()
    for mod, funcs in sites.items():
        code=(t.IR/"Protagonist"/(mod+".c")).read_text("utf8")
        for f in funcs.split():
            intro='int site_guard __attribute__((cleanup(leave_site)))='+str(names.index(f))+';tick(site_guard);'
            if f=="StepReuse_original":
                intro=intro.replace("="+str(names.index(f))+";", "=lean_obj_tag(x_1)==0?"+str(names.index(f))+":"+str(names.index("execute"))+";")
            if f=="request":
                intro='long long freq; QueryPerformanceFrequency(&freq); emit_event(freq,0);'+intro
            code,n=re.subn(r'(LEAN_EXPORT [^\n]* l_Joint_'+f+r'\([^\n]*\) \{)',lambda m:m[1]+"\n"+intro,code)
            assert n==1,f
        path=d/(mod+".c")
        path.write_text(header+code,encoding="utf8")
        obj=path.with_suffix(".o")
        subprocess.run(["leanc","-O2","-c",path,"-o",obj],cwd=t.ROOT,check=True)
        idx,=[i for i,line in enumerate(rsp) if "/Protagonist/"+mod+".c.o" in line.replace("\\\\","/")]
        rsp[idx]='"'+obj.as_posix()+'"'
    (d/"test.rsp").write_text("\n".join(rsp),encoding="utf8")
    exe=d/"profile.exe"
    subprocess.run(["leanc","-o",exe,"@"+str(d/"test.rsp")],cwd=t.ROOT,check=True)
    return exe

def parse(data,ms):
    if "StepReuse_original" in names:
        names[names.index("StepReuse_original")]="normalize"
    stack=[]
    times=Counter()
    calls=Counter()
    done=Counter()
    for x,n in struct.iter_unpack("<qq",data[:len(data)//16*16]):
        if n==0:
            freq=x
            last=None
            stack=[]
            times.clear()
            calls.clear()
            done.clear()
            continue
        if last and stack:
            times[stack[-1]]+=(x-last)*1000/freq
        last=x
        if n>0:
            stack.append(names[n])
            calls[names[n]]+=1
        else:
            assert stack.pop()==names[-n]
            done[names[-n]]+=1
    tail=max(0,ms-sum(times.values()))
    if stack:
        times[stack[-1]]+=tail
    return dict(active=stack,tailEstimateMs=round(tail,2),exclusiveMs={k:round(v,2) for k,v in times.most_common()},calls=calls,completed=done)

def main():
    if not __debug__:
        raise RuntimeError("必须启用断言")
    rows=list(map(json.loads,source.read_bytes().splitlines()))
    lock=t.lock()
    assert rows[0]["exe"]==t.sha(t.EXE.read_bytes())
    cases={r["case"]:r for r in rows if r["event"]=="path"}
    results=[]
    with tempfile.TemporaryDirectory() as tmp:
        d=Path(tmp)
        exe=build(d)
        for r in rows:
            if r.get("status")!="timeout":
                continue
            case=r["case"]
            prev=[x for x in rows if x["event"]=="solve" and x["case"]==case and x["mode"]==r["mode"]]
            with (d/"log").open("wb") as log, subprocess.Popen([exe],stdin=-1,stdout=-1,stderr=log) as p:
                for j,x in enumerate(prev):
                    q=cases[case]["queries"][j]
                    if r["mode"]=="inc" and j:
                        q=dict(q,op="append",version=j)
                    row=solve(p,q)
                    if row["status"]=="timeout":
                        break
                    if j<r["stage"]:
                        assert row["keys"]==x["keys"]
            detail=parse((d/"log").read_bytes(),row["ms"])
            results.append(dict(case=case,mode=r["mode"],stage=j,**row,**detail))
            print(case,j,row["status"],detail["active"][-1:],list(detail["exclusiveMs"].items())[:4],detail["completed"]["Session_one"],flush=True)
    assert lock==t.lock()
    out.write_text(json.dumps(dict(input=t.sha(source.read_bytes()),exe=rows[0]["exe"],results=results),ensure_ascii=False,indent=2)+"\n","utf8")

if __name__=="__main__":
    main()
