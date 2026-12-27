"""同机两程序、只读原轨迹、另加未收录 LL 全实机超字长分页。"""
from pathlib import Path
from time import perf_counter
from statistics import median
from hashlib import sha256
from copy import deepcopy
from contextlib import contextmanager
from ctypes import Structure, sizeof, c_ulong, c_size_t, c_void_p, byref, WinDLL
from paths import cases
import sys, subprocess, json, platform, tempfile, shutil

class Memory(Structure):
    _fields_=[("cb",c_ulong),("PageFaultCount",c_ulong)]+[(k,c_size_t) for k in (
        "PeakWorkingSetSize","WorkingSetSize","QuotaPeakPagedPoolUsage","QuotaPagedPoolUsage",
        "QuotaPeakNonPagedPoolUsage","QuotaNonPagedPoolUsage","PagefileUsage","PeakPagefileUsage")]
def peaks(p):
    m=Memory()
    m.cb=sizeof(m)
    if not WinDLL("psapi").GetProcessMemoryInfo(c_void_p(int(p._handle)),byref(m),m.cb):
        raise OSError("无法读取测试所启动子进程的峰值")
    return dict(peakWorkingBytes=m.PeakWorkingSetSize,peakCommitBytes=m.PeakPagefileUsage)
@contextmanager
def open_client(exe):
    p=subprocess.Popen([exe],cwd=exe.parent,encoding="utf8",stdin=subprocess.PIPE,stdout=subprocess.PIPE)
    def call(op,**kw):
        p.stdin.write(json.dumps(dict(op=op,**kw),ensure_ascii=False)+"\n")
        p.stdin.flush()
        r=json.loads(p.stdout.readline())
        if "error" in r:raise ValueError((op,r["error"]))
        return r["ok"]
    try:yield call,p
    finally:
        p.stdin.close()
        assert p.wait()==0
        p.stdout.close()
        import time
        time.sleep(0.15)
def timeit(f):
    t=perf_counter()
    y=f()
    return round((perf_counter()-t)*1000,3),y

def novel():
    c=deepcopy(cases[16]["config"])
    for a,z in [("教主","神社"),("临时工","都市"),("小女孩","学校"),("妹妹","神社"),("护士","医院"),
            ("巫女","神社"),("大小姐","学校"),("教师","学校"),("异界人","神社"),("住院患者","医院"),("御神木","神社")]:
        c["roster"].append(dict(name=a,role=dict(front="平民",back=None),origin=z,sources=[]))
    c["days"]=len(c["roster"])
    c["calendar"]=[dict(c["calendar"][0],day=i+1,actor=row["name"]) for i,row in enumerate(c["roster"])]
    return c,cases[16]["inputs"][:9]

def large(exe):
    c,inputs=novel()
    with open_client(exe) as (call,p):
        start=call("initialize",config=c)["id"]
        run=call("expand",id=start,labels=inputs)
        i=run["result"]["id"]
        entry=run["result"]["entry"]
        print("整组前缀",len(run["labels"]),entry["after"]["phase"],entry["after"]["pc"],flush=True)
        names=[r["name"] for r in c["roster"]]
        width=len(c["calendar"])
        n=len(names)**width
        assert n>2**64
        def expected(x):
            vals=[names[(x//len(names)**j)%len(names)] for j in reversed(range(width))]
            return {"pick":{"group":["2"],"arg":{"choice":{"name":"推理","args":vals}}}}
        durations=[]
        for k in [0,1,n//2,2**64+1,n-2,n-1,n]:
            ms,page=timeit(lambda:call("page",id=i,offset=k,size=3))
            assert page==[expected(j) for j in range(k,min(n,k+3))],(k,page[:1])
            durations.append([k,ms])
            if k in (0,n-1):
                opt=call("successors",id=i,offset=k,size=1)[0]
                assert opt["entry"]["label"]==expected(k)
                other=call("step",id=i,label=expected(k))
                assert call("state",id=other["id"])==call("state",id=opt["id"])
        answer={"pick":{"group":["2"],"arg":{"choice":{"name":"推理","args":names}}}}
        end=call("expand",id=i,labels=[answer])
        s=end["result"]["id"]
        out=call("outcome",id=s)
        assert out==["2"],out
        labels=run["labels"]+end["labels"]
        replay=call("replay",id=start,labels=labels)["id"]
        assert call("state",id=s)==call("state",id=replay)
        for who in ["J","0","1","2"]:
            assert call("observe",id=s,seat=who)==call("observe",id=replay,seat=who)
        return dict(cardinality=n,width=width,steps=len(labels),pageMs=durations,**peaks(p))

def small(exe):
    c=json.loads(Path("tests/configs.json").read_bytes())[0]
    with open_client(exe) as (call,p):
        i=call("initialize",config=c)["id"]
        while True:
            t=call("successors",id=i,offset=0,size=1)[0]
            i=t["id"]
            if t["entry"]["after"]["phase"]=="2":break
        ts=[]
        for _ in range(7):
            ms,first=timeit(lambda:call("successors",id=i,offset=0,size=1))
            ts.append(ms)
        before=peaks(p)
        full,domain=timeit(lambda:call("enabled",id=i))
        labels=domain["labels"]
        assert labels[0]==first[0]["entry"]["label"]
        n=len(labels)
        def pages():
            count=0
            for j in range(0,n,2048):
                part=call("page",id=i,offset=j,size=2048)
                assert part==labels[j:j+2048]
                count+=len(part)
            assert count==n and call("page",id=i,offset=n,size=1)==[]
        page,_=timeit(pages)
        return dict(count=n,medianFirstMs=median(ts),firstOnly=before,fullMs=full,pagesMs=page,**peaks(p))

def route(exe,case):
    with open_client(exe) as (call,p):
        i=call("initialize",config=case["config"])["id"]
        ms,x=timeit(lambda:call("expand",id=i,labels=case["inputs"]))
        assert len(x["labels"])==case["steps"]
        elapsed,y=timeit(lambda:call("replay",id=i,labels=x["labels"]))
        assert call("state",id=y["id"])==call("state",id=x["result"]["id"])
        return dict(case=case["case"],expandMs=ms,replayMs=elapsed,**peaks(p))

def main():
    from control_binary import legacy
    doc={"platform":platform.platform()}
    for name in (["algebra"] if "--large" in sys.argv else ["forward","algebra"]):
        with tempfile.TemporaryDirectory(dir=".",prefix="profile-algebra-") as d:
            exe=Path(d).resolve()/(name+".exe")
            shutil.copyfile(legacy() if name=="forward" else Path(".lake/build/bin")/exe.name,exe)
            data={"hash":sha256(exe.read_bytes()).hexdigest(),"bytes":exe.stat().st_size}
            doc[name]=data
            data["LL"]=large(exe)
            print(name,data["LL"],flush=True)
            if "--large" in sys.argv:continue
            data["FS"]=small(exe)
            print(name,data["FS"],flush=True)
            data["games"]=[route(exe,c) for c in cases]
            print(name,"路径合计 ms",*[round(sum(r[k] for r in data["games"]),2) for k in ("expandMs","replayMs")],flush=True)
        assert not Path(d).exists()
    if "--record" in sys.argv and "--large" not in sys.argv:
        Path("audit/algebra/timing-"+doc["algebra"]["hash"][:10]+".json").write_text(json.dumps(doc,ensure_ascii=False,indent=1)+"\n","utf8")
if __name__=="__main__":main()
