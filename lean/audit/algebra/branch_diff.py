"""逐个原始输入点核对两进程原始改选标签、步数和抵达的下一次交互。"""
from paths import cases, digest
from pathlib import Path
from contextlib import contextmanager
from concurrent.futures import ThreadPoolExecutor
from collections import Counter
from hashlib import sha256
import tempfile, shutil, subprocess, sys, json

@contextmanager
def process(binary,case):
    p=subprocess.Popen([binary],stdin=subprocess.PIPE,stdout=subprocess.PIPE,encoding="utf8")
    def ask(op,**kw):
        p.stdin.write(json.dumps(dict(op=op,**kw),ensure_ascii=False)+"\n")
        p.stdin.flush()
        r=json.loads(p.stdout.readline())
        if "error" in r: raise ValueError((op,r["error"],kw))
        return r["ok"]
    try:
        ask("initialize",config=case["config"])
        yield ask
    finally:
        p.stdin.close()
        assert p.wait()==0

def run(idx):
    case=cases[idx]
    diffs=Counter()
    count=before=after=0
    examples={}
    with process(old,case) as a,process(new,case) as b:
        i=j=0
        for label in case["inputs"]:
            x=a("expand",id=i,labels=[])
            y=b("expand",id=j,labels=[])
            assert x["labels"]==y["labels"]
            i=x["result"]["id"]
            j=y["result"]["id"]
            d=a("domain",id=i)
            f=b("domain",id=j)
            assert d==f,(idx,i,d.keys(),f.keys())
            if "hands" in d:
                n=len(d["hands"])*len(d["positions"])
                options=[a("page",id=i,offset=k,size=1)[0] for k in dict.fromkeys([0,n//2,n-1])]
                assert options==[b("page",id=j,offset=k,size=1)[0] for k in dict.fromkeys([0,n//2,n-1])]
            else:options=d["labels"]
            for item in options:
                if item==label:continue
                x=a("expand",id=i,labels=[item])
                y=b("expand",id=j,labels=[item])
                u,v=len(x["labels"]),len(y["labels"])
                count+=1;before+=u;after+=v
                ac=x["result"];bc=y["result"]
                ox,oy=ac["entry"]["after"],bc["entry"]["after"]
                # 旧域以具体对象显示推理幂域。仅在有差异时展开下一可见输入。
                if u!=v or ox["phase"]!=oy["phase"] or ac["entry"]["messages"]!=bc["entry"]["messages"]:
                    key=(u,v,ox["phase"],oy["phase"],str(oy["pc"]))
                    diffs[key]+=1
                    if key not in examples:
                        xs=a("state",id=ac["id"])["log"][-u:]
                        ys=b("state",id=bc["id"])["log"][-v:]
                        def details(es):
                            return [[e["after"]["phase"],e["after"]["pc"],e["messages"]] for e in es]
                        examples[key]=[item,details(xs),details(ys),a("page",id=ac["id"],offset=0,size=4)==b("page",id=bc["id"],offset=0,size=4)]
            i=a("step",id=i,label=label)["id"]
            j=b("step",id=j,label=label)["id"]
    print(idx,count,before,after,list(diffs.items())[:6],flush=True)
    return dict(index=idx,count=count,old=before,new=after,delta=[[k,n,examples[k]] for k,n in diffs.items()])

if __name__=="__main__":
    old=Path(".lake/build/bin/forward.exe").resolve()
    with tempfile.TemporaryDirectory(dir=".",prefix="diff-check-") as tmp:
        new=Path(tmp).resolve()/"algebra.exe"
        shutil.copyfile(Path(".lake/build/bin")/new.name,new)
        sha=sha256(new.read_bytes()).hexdigest()
        with ThreadPoolExecutor(max_workers=4) as pool:
            rows=list(pool.map(run,[int(k) for k in sys.argv if k.isdecimal()] or range(len(cases))))
    assert not Path(tmp).exists()
    if "--record" in sys.argv:
        Path("audit/algebra/diff-"+sha[:10]+".json").write_text(json.dumps(dict(sha=sha,old=sha256(old.read_bytes()).hexdigest(),cases=rows),ensure_ascii=False,indent=1)+"\n","utf8")
    print({k:sum(r[k] for r in rows) for k in ("count","old","new")})

