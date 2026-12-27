"""先关闭隔离原生进程，再启动数学复算。预期仅取原先的 17 路和两条对照。"""
import sys, json, os, shutil, tempfile, hashlib, subprocess
from pathlib import Path
from copy import deepcopy
from dataclasses import replace
from paths import cases, digest
sys.path[:0]=[str(Path("tests").resolve()),str(Path("..").resolve())]

def capture(exe,case):
    p=subprocess.Popen([exe],cwd=exe.parent,env=dict(PATH="",**{k:os.environ[k] for k in ("SYSTEMROOT","WINDIR","TEMP","TMP") if k in os.environ}),
                       stdin=subprocess.PIPE,stdout=subprocess.PIPE,encoding="utf8")
    def ask(op,**kw):
        p.stdin.write(json.dumps(dict(op=op,**kw),ensure_ascii=False)+"\n")
        p.stdin.flush()
        r=json.loads(p.stdout.readline())
        if "error" in r: raise ValueError((op,r["error"]))
        return r["ok"]
    try:
        start=ask("initialize",config=case["config"])["id"]
        views={i:ask("observe",id=start,seat=i) for i in ("J","0","1","2")}
        exp=ask("expand",id=start,labels=case["inputs"])
        i=start
        domains=[]
        entries=[]
        for label in exp["labels"]:
            domains.append(ask("domain",id=i))
            r=ask("step",id=i,label=label)
            i=r["id"]
            entries.append(r["entry"])
        assert ask("outcome",id=i)
        assert ask("page",id=i,offset=0,size=1)==[]
        replay=ask("replay",id=start,labels=exp["labels"])["id"]
        state=ask("state",id=i)
        assert state["log"]==entries
        assert ask("state",id=replay)==state==ask("state",id=exp["result"]["id"])
        for seat in views:
            actual=ask("observe",id=i,seat=seat)
            assert actual["messages"]==[[m["kind"],m["args"]] for e in entries for m in e["messages"] if seat in m["audience"]]
            assert ask("observe",id=replay,seat=seat)==actual==ask("observe",id=exp["result"]["id"],seat=seat)
        return tuple(case["case"]),domains,entries,views
    finally:
        p.stdin.close()
        assert p.wait()==0

def actual(a):
    zones={}
    for (who,(kind,serial)),(where,target) in a["zones"]:
        if where!="库存":zones[who,kind,serial]=(where,target) if target is not None else where
    for (who,(kind,serial)),xs in a["placedAt"]:
        zones[who,kind,serial]=(*zones[who,kind,serial],frozenset(xs))
    return dict(loop=a["loop"],day=a["day"],leader=None if a["leader"] is None else int(a["leader"]),phase=a["phase"],
         loc=dict(a["loc"]),dead=set(a["dead"]),tokens={tuple(k):v for k,v in a["tokens"]},meter=a["meter"],
         zones=zones,ex=dict(enumerate(a["attached"],1)),demands=set(a["demands"]),answered=set(map(tuple,a["answered"])),
         letters="".join(a["letters"]) or None,eligible=set(a["eligible"]),territory=a["territory"],
         winner=set(a["pc"]["winner"]) if isinstance(a["pc"],dict) else set(),lock=a["winners"] or None)

def compare(c,path,t,domains,entries,views):
    c.compare_initial(path,t,views)
    c.compare_inputs(path,t,domains,entries)
    s=t.initial
    for i,(r,e,(mode,g,talk,domain),d) in enumerate(zip(t.s.log,entries,t.domains,domains,strict=True)):
        c.same(path,i,"F8 模式",mode,{"自动":"τ"}.get(d["mode"],d["mode"]))
        c.same(path,i,"F8 控制",sorted(map(str,g)),sorted(d["group"]))
        c.same(path,i,"F4 商议",sorted(map(str,talk)),sorted(d["discussion"]))
        if mode=="τ":
            c.same(path,i,"F8 自动标签",(["auto"],"auto"),(d["labels"],e["label"]))
        s=replace(s,**dict(r.delta))
        y=actual(e["after"])
        x=c.expected_state(s)
        x.update(letters="".join(s.h.letters) if s.h.letters else None,eligible=set(map(str,s.h.eligible or ())),
                 winner=set(map(str,s.q.winner or ())),territory=s.b.territory,lock=s.q.lock)
        for k,v in x.items(): c.same(path,i,"F3 "+k,v,y[k])
        ref=list(c.ref_messages(r,s))
        obs=list(c.live_messages(e))
        for seat in ["J","0","1","2",None]:
            def view(ms):return c.canonical([m for m in ms if seat is None or seat in m[0]])
            c.same(path,i,f"F4 消息 {seat or '全体'}",view(ref),view(obs))

def main():
    import concurrent.futures
    ids=[int(i) for i in sys.argv[1:] if i.isdecimal()] or list(range(19))
    saved=[]
    with tempfile.TemporaryDirectory(dir=".",prefix="verify-algebra-") as tmp:
        exe=Path(tmp).resolve()/"algebra.exe"
        shutil.copyfile(Path(".lake/build/bin")/exe.name,exe)
        sha=hashlib.sha256(exe.read_bytes()).hexdigest()
        with concurrent.futures.ThreadPoolExecutor(max_workers=3) as pool:
            for case in pool.map(lambda i:capture(exe,cases[i]),ids):
                print("已封存",case[0],len(case[2]),flush=True)
                saved.append(case)
        assert list(exe.parent.iterdir())==[exe]
    assert not Path(tmp).exists()
    import Compare as c
    from verification.reference import Transcript,Placement,Use,Option
    c.Placement,c.Use,c.Option=Placement,Use,Option
    report={"sha256":sha,"cases":[]}
    for path,domains,entries,views in saved:
        t=Transcript(*path).expand()
        row=dict(path=path,steps=len(entries),log=digest(entries),domains=digest(domains))
        report["cases"].append(row)
        try:
            compare(c,path,t,domains,entries,views)
            for kind in ("盘面","事件"):
                changed=deepcopy(entries)
                i,msg=next((i,m) for i,e in enumerate(changed) for m in e["messages"] if m["kind"]==kind)
                msg["args"][2 if kind=="盘面" else 0]="篡改"
                try:compare(c,path,t,domains,changed,views)
                except AssertionError as err:
                    assert f"第{i}边 F4 消息" in str(err) and "篡改" in str(err)
                    row[kind]=i
                else:raise AssertionError("漏报 "+kind)
        except AssertionError as e:row["error"]=str(e)
        print(path,row.get("error","通过")[:280])
    if "--record" in sys.argv:
        Path("audit/algebra/independent-"+sha[:10]+".json").write_text(json.dumps(report,ensure_ascii=False,indent=1)+"\n","utf8")
    assert not any("error" in row for row in report["cases"])
if __name__=="__main__":main()
