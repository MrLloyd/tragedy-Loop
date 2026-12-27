"""独立复算只在外部进程测试中导入。逐条对齐，包括空输出自动边。"""
from Routes import Client,run,paths
from itertools import combinations,permutations
from dataclasses import replace
from copy import deepcopy
import sys,json,hashlib
from pathlib import Path

def same(path,n,key,x,y):
    if x!=y:raise AssertionError(f"{path} 第{n}边 {key} 预期 {str(x)[:350]} 实际 {str(y)[:350]}")

def reference(pc,x):
    if pc=="选队长":return ("leader",x)
    if pc=="商议":return ("vote",x=="一致放弃")
    if pc=="字母":return ("draw","".join(x))
    if pc=="放置":return frozenset((k.kind,k.serial,t) for k,t in x.items())
    if pc=="答题":return ("answer",*x[0],x[1])
    if pc=="C推理":return ("推理",x[1])
    if pc=="拒绝":return ("拒绝" if x else "接受",)
    if pc=="邪教徒":return ("禁密",x[0][0],"放弃",";")
    if pc=="日末前置":return ("地缚","J",x[0][1],";")
    if pc=="日初" and x!="放弃":return ("感应",x)
    if isinstance(x,Option):return ("能力",x.source,x.ability,*x.params)
    if isinstance(x,Use):return ("友好",x.actor,str(x.number),*x.params)
    return (x,) if isinstance(x,str) else x

def actual(l):
    if "draw" in l:return ("draw",l["draw"]["order"])
    a=l["pick"]["arg"]
    k,v=next(iter(a.items()))
    if k=="leader":return (k,v["i"])
    if k=="vote":return (k,v["giveUp"])
    if k=="play":return frozenset((*x,y) for x,y in zip(v["cards"],v["targets"],strict=True))
    if k=="answer":return (k,*v["key"],v["role"])
    name,args=v["name"],v["args"]
    if name=="能力":args=args[:2]+args[3:]
    if name=="友好":args=args[:2]+args[4:]
    return (name,*args)

def compare_inputs(path,t,domains,entries):
    r=[(i,e,d) for i,(e,d) in enumerate(zip(t.s.log,t.domains,strict=True)) if d[0]!="τ"]
    l=[(i,e,d) for i,(e,d) in enumerate(zip(entries,domains,strict=True)) if d["mode"]!="自动"]
    same(path,0,"F8 玩家边数",len(r),len(l))
    for (_,e,(mode,g,talk,dom)),(i,u,d) in zip(r,l):
        pc=e.source.pc
        for k,x,y in [("模式",mode,d["mode"]),("控制",set(map(str,g)),set(d["group"])),
                      ("商议",set(map(str,talk)),set(d["discussion"])),("标签",reference(pc,e.label.value),actual(u["label"]))]:
            same(path,i,"F4 "+pc+k,x,y)
        if isinstance(dom,Placement):
            xs={frozenset((a.kind,a.serial) for a in cs) for cs in combinations(dom.hand,dom.count)}
            ys={frozenset(map(tuple,h)) for h in d["hands"]}
            same(path,i,"G6 组合",xs,ys)
            same(path,i,"G6 单射",set(permutations(dom.targets,dom.count)),set(map(tuple,d["positions"])))
            same(path,i,"G6 重复",len(xs)*len(set(map(tuple,d["positions"]))),len(d["hands"])*len(d["positions"]))
        else:
            xs={reference(pc,v) for v in dom}
            ys={actual(v) for v in d["labels"]}
            same(path,i,"F8 "+pc+" 选项差",xs-ys,ys-xs)
            same(path,i,"F8 "+pc+" 重数",len(dom),len(d["labels"]))

def zone(v):
    if isinstance(v,str):return {"hand":"手中","stock":"库存","used":"已用","excluded":"除外"}[v]
    k,t=next(iter(v.items()))
    return ("暗置" if k=="hidden" else "明置",t["target"])

def actual_state(a):
    b=a["board"]
    zones={(str(o["hero"]["i"]) if o!="author" else "J",k,i):zone(w) for (o,(k,i)),w in b["zones"] if w!="stock"}
    snapshots={(str(o["hero"]["i"]) if o!="author" else "J",k,i):frozenset(v) for (o,(k,i)),v in b["placedAt"]}
    for key,allowed in snapshots.items():zones[key]=(*zones[key],allowed)
    return dict(loop=a["loop"],day=a["day"],leader=a["leader"],phase=a["phase"],loc=dict(b["loc"]),
       dead=set(b["dead"]),tokens={tuple(k):v for k,v in b["tokens"]},meter=b["meter"],zones=zones,
       ex=dict(b["ex"]),demands=set(a["demands"]),answered=set(map(tuple,a["answered"])))

def expected_state(s):
    b=s.b
    return dict(loop=s.p.loop,day=s.p.day,leader=s.p.leader,phase=str(s.p.phase),
       loc={a:z for a,z in b.loc.items() if z!="候场"},dead=set(b.dead),tokens=dict(b.n),meter=b.x,
       ex={k:v for k,v in b.ex.items() if type(k)==int},demands=set(s.q.demands),answered=set(s.h.answered),
       zones={(str(k.owner),k.kind,k.serial):v for k,v in b.zone.items() if v!="库存"})

def cursor(a):
    st=a["stack"]
    if not st:
        pc=a["pc"]
        return {"before":"轮前","discuss":"商议","reset":"复原","letters":"字母",
                "answer":"答题","judge":"判题","prepare":"决战准备","finish":"终局"}[pc if isinstance(pc,str) else next(iter(pc))]
    key,data=next(iter(st[0].items()))
    if key=="run":
        name=data["job"]["name"]
        return {"强制":"阶段强制"}.get(name,name)
    return {"submit":"提交","tail":"来源尾","completed":"完成后","resumeAt":"随后"}[key]

def panel_fields(args):
    result={}
    while args:
        end=args.index(";")
        key=args.index("=")
        field=tuple(args[:key])
        assert key<end and field not in result
        result[field]=tuple(args[key+1:end])
        args=args[end+1:]
    return result

def ref_messages(r,s):
    for g,k,x in r.messages:
        who=tuple(sorted(map(str,g)))
        if k=="盘面":
            fields={}
            for key,v in x.items():
                if key=="EX":key="槽"
                if key in ("主人公死亡","失败"):
                    yield who,key,()
                elif key=="胜者":yield who,"终局",tuple(sorted(map(str,v)))
                elif isinstance(key,tuple) and key[0]=="授予":
                    yield who,"授予",(*map(str,key[1:]),str(v))
                else:
                    name=(key,) if isinstance(key,str) else tuple(map(str,key))
                    vals=(v[0],"死" if v[1] else "活") if isinstance(v,tuple) else (str(v),)
                    fields[name]=vals
            if fields:yield who,k,tuple(sorted(fields.items()))
            continue
        if k=="事件":xs=[x[0],"发生" if x[1] else "未发生"]
        elif k=="发生依据":xs=[x[1][2],str(x[1][1]),str(x[5]),*x[2]]
        elif k in ("判定","整组判定"):xs=["正确" if x else "错误"]
        elif k=="作答":xs=[*x[0],x[1]]
        elif k=="C推理":xs=[str(x[0]),*map(x[1].get,sorted(x[1]))]
        elif k=="资格":xs=sorted(map(str,x))
        elif k=="友好声明":xs=[x[0],str(x[1]),*x[2]]
        elif k=="轮末失败依据":xs=sorted("/".join(y) if isinstance(y,tuple) else y for y in x)
        elif k=="幕后效果":xs=sorted("/".join((*source,verb)) for source,verb in x)
        elif k=="身份变化":xs=sorted(x.items())
        elif k=="手牌":xs=sorted((a.kind,str(a.serial)) for a in x)
        elif k=="选择" and r.source.pc=="放置":
            k="暗置"
            xs=sorted((card.kind,str(card.serial),t) for card,t in x.items())
        elif k=="选择" and r.source.pc=="商议":k,xs="商议",[x]
        elif k=="选择" and r.source.pc=="日末前置":xs=[a for _,a in x]
        elif k=="选择" and r.source.pc=="邪教徒":xs=list(reference("邪教徒",x)[1:])
        else:xs=[x] if isinstance(x,str) else list(x)
        yield who,k,tuple(xs)
    if r.source.pc=="决战准备":
        yield ("0","1","2","J"),"复原",tuple(sorted((a,z) for a,z in s.b.loc.items() if z!="候场"))

def live_messages(e):
    for m in e["messages"]:
        k,x=m["kind"],m["args"]
        if k=="盘面":x=sorted(panel_fields(x).items())
        elif k in {"手牌","身份变化","复原","暗置"}:
            w=3 if k=="暗置" else 2
            x=sorted(zip(*[iter(x)]*w,strict=True))
        elif k in {"资格","终局","轮末失败依据","幕后效果"}:x=sorted(x)
        yield tuple(sorted(m["audience"])),k,tuple(x)

def canonical(msgs):
    # 复算把下列键作为盘面差分，协议拆为专用消息。只在同一步内重组。
    panel={"盘面","终局","失败","主人公死亡","授予","复原"}
    delta=[m for m in msgs if m[1] in panel]
    rest=[m for m in msgs if m[1] not in panel]
    return sorted(delta),rest

def continuations(s):
    # 独立复算到达最后一个游标才压入其固定续帧，Lean 会提前保存这段续帧。
    frames=[j.pc for j in s.q.stack]
    if not frames:return []
    tail={"轮初强制":["步骤尾","轮初任意"],"登场":["日初","开始放置"],"日初":["开始放置"],
          "翻开":["方向","邪教徒","回收"],"方向":["邪教徒","回收"],"邪教徒":["回收"],
          "增加":["减少","回收"],"减少":["回收"],"阶段强制":["步骤尾","任意"],
          "事件":["事件尾"],"轮末取舍":["快照","分流"],"快照":["分流"],
          "日末前置":(["步骤尾"] if s.c.module=="HSA" else [])+["阶段强制","步骤尾","任意"]}
    return frames+tail.get(frames[-1],[])

def record_diff(r,old,s):
    for k,*v in r.records:
        if k=="发生":args=[v[0][2],str(v[0][1]),str(v[4]),*v[1]]
        elif k=="事件完成":args=[v[1],*v[0],""] if len(v[0])==1 else [v[1],*v[0]]
        elif k=="轮末失败":args=sorted("/".join(y) if isinstance(y,tuple) else y for y in v[0])
        elif k=="中断":
            assert v==[("HSA",9)]
            args=["附身"]
        elif k=="完成":
            if v[1]=="HSA.R3":k,args="轮初完成",[v[1]]
            else:args=v[:3]
        elif k in ("声明","拒绝"):
            _,seat,u=v[0]
            args=([str(seat)] if k=="声明" else [])+[u.actor,str(u.number),s.b.loc[u.actor],"",*u.params]
        else:args=list(map(str,v))
        tm=s.p
        yield (tm.loop,tm.day,str(tm.phase),k,tuple(args))
    # EX 的动作记录是盘面变化的额外索引。由独立盘面推出。
    if r.source.pc=="提交":
        for n,z in s.b.ex.items():
            if type(n)==int and old.b.ex.get(n)!=z:
                k,args=("移交EX",(str(n),z)) if n in old.b.ex else ("附着",(z,))
                yield (s.p.loop,s.p.day,str(s.p.phase),k,args)

def check_history(path,i,r,old,s,a,prior):
    stack=[cursor({"stack":[j]}) for j in a["stack"]] if a["pc"]=="active" else ([] if cursor(a)=="终局" else [cursor(a)])
    same(path,i,"G4 续帧",continuations(s),stack)
    same(path,i,"F3 旧记录",prior,a["records"][:len(prior)])
    delta=[(tm["loop"],tm["day"],tm["point"],j["name"],tuple(j["args"])) for tm,j in a["records"][len(prior):]]
    same(path,i,"F3 追加记录",sorted(record_diff(r,old,s)),sorted(delta))
    same(path,i,"G5 prev",s.h.prev is not None,a["prev"] is not None)
    if s.h.prev is not None:
        b=expected_state(replace(s,b=s.h.prev.b))
        v=actual_state(dict(a,board=a["prev"]))
        for k in ("loc","dead","tokens","meter","zones","ex"):same(path,i,"G5 prev."+k,b[k],v[k])

def compare_steps(path,t,domains,entries):
    s=t.initial
    pc="选队长"
    for i,(r,e,(mode,g,talk,domain),d) in enumerate(zip(t.s.log,entries,t.domains,domains,strict=True)):
        same(path,i,"G4 程序位置",r.source.pc,pc)
        same(path,i,"F8 模式",mode,{"自动":"τ"}.get(d["mode"],d["mode"]))
        same(path,i,"F8 控制",sorted(map(str,g)),sorted(d["group"]))
        same(path,i,"F4 商议",sorted(map(str,talk)),sorted(d["discussion"]))
        if mode=="τ":
            same(path,i,"F8 自动域",(None,),domain)
            same(path,i,"F8 自动标签",(["auto"],"auto"),(d["labels"],e["label"]))
        old=s
        s=replace(s,**dict(r.delta))
        a=e["after"]
        check_history(path,i,r,old,s,a,entries[i-1]["after"]["records"] if i else [])
        pc=cursor(a)
        x,y=expected_state(s),actual_state(a)
        x.update(letters="".join(s.h.letters) if s.h.letters else None,eligible=set(map(str,s.h.eligible or ())),
                 winner=set(map(str,s.q.winner or ())),territory=s.b.territory,lock=s.q.lock,tasks=list(s.q.tasks))
        y.update(letters=a["letters"],eligible=set(a["eligible"]),territory=a["board"]["territory"],
                 winner=set(a["pc"]["finish"]["who"]) if pc=="终局" else set(),lock=a["lock"],tasks=a["tasks"])
        for k,v in x.items():same(path,i,"F3 "+k,v,y[k])
        ref=list(ref_messages(r,s))
        obs=list(live_messages(e))
        for seat in ["J","0","1","2",None]:
            def view(ms):return canonical([m for m in ms if seat is None or seat in m[0]])
            same(path,i,f"F4 消息 {seat or '全体'}",view(ref),view(obs))
    same(path,len(entries),"F8 终局","终局",pc)
def compare_initial(case,t,views):
    for seat,obs in views.items():
        same(case,-1,"F4 初始消息",[],obs["messages"])
        initial=dict(obs["initial"])
        hidden=initial.pop("secret")
        pub=t.s.c.pub
        expected={k:pub.get(k) for k in ("m","days","loops","talk","d")}
        expected["calendar"]=[[day,list(row)] for day,row in pub["calendar"].items()]
        for k,v in {"R":"rules","E":"incidents","I":"roles"}.items():expected[v]=list(t.names[k])
        same(case,-1,"F4 初见 "+seat,expected,initial)
        if seat!="J":
            same(case,-1,"F4 秘密表 "+seat,None,hidden)
            continue
        sec=t.s.c.sec
        for k in ("title","y","x"):same(case,-1,"F4 "+k,list(sec[k]) if k=="x" else sec[k],hidden[k])
        same(case,-1,"F4 附参",dict(sec["extras"]),{k:v for k,v in hidden["extra"].items() if v is not None})
        same(case,-1,"F4 真实日历",dict(sec["events"]),{e["day"]:(e["event"],e["actor"],e["secret"]) for e in hidden["calendar"]})
        same(case,-1,"F4 名单",sorted(sec["roster"]),sorted(v["name"] for v in hidden["roster"]))
        for v in hidden["roster"]:
            a=v["name"]
            r=v["role"]
            role=(r["front"],r["back"]) if r and r["back"] else r["front"] if r else None
            same(case,-1,"F4 身份 "+a,sec["roles"].get(a),role)
            same(case,-1,"F4 初区 "+a,sec["origins"][a],v["origin"])
            same(case,-1,"F4 来源 "+a,sorted(sec["sources"].get(a,[])),sorted(map(tuple,v["sources"])))

if __name__=="__main__":
    binary=Path(".lake/build/bin/forward.exe")
    proof={"binarySHA256":hashlib.sha256(binary.read_bytes()).hexdigest(),"cases":[]}
    app=Client(binary)
    total=0
    saved=[]
    for case in paths():
        domains=[]
        c,labels,entries,_=run(app,*case,record=domains)
        start=app.call("initialize",config=c)["id"]
        views={seat:app.call("observe",seat=seat,id=start) for seat in ["J","0","1","2"]}
        saved.append((case,domains,entries,views))
    app.p.stdin.close()
    assert app.p.wait(timeout=10)==0
    from verification.reference import Transcript,Placement,Use,Option
    for case,domains,entries,views in saved:
        t=Transcript(*case).expand()
        compare_initial(case,t,views)
        compare_inputs(case,t,domains,entries)
        compare_steps(case,t,domains,entries)
        row=dict(case=list(case),steps=len(entries),auto=sum(e["label"]=="auto" for e in entries),
                 first=entries[0]["label"],winner=entries[-1]["after"]["pc"]["finish"]["who"])
        proof["cases"].append(row)
        changed=deepcopy(entries)
        args=changed[0]["messages"][0]["args"]
        assert args[:2]==["队长","="]
        args[2]="篡改"
        try:compare_steps(case,t,domains,changed)
        except AssertionError as e:
            assert "第0边 F4 消息" in str(e) and "篡改" in str(e)
            row["tamperLeader"]=str(e)
        else:raise AssertionError("未检出首条篡改")
        changed=deepcopy(entries)
        event=next(m for e in changed for m in e["messages"] if m["kind"]=="事件")
        event["args"][0]="篡改"
        try:compare_steps(case,t,domains,changed)
        except AssertionError as e:
            assert "F4 消息" in str(e) and "篡改" in str(e)
            row["tamperEvent"]=str(e)
        else:raise AssertionError("未检出篡改")
        total+=len(entries)
    report=Path("audit/comparison.json")
    if "--record" in sys.argv:
        report.write_text(json.dumps(proof,indent=2,ensure_ascii=False)+"\n","utf8")
    else:
        assert json.loads(report.read_text("utf8"))==proof
    print("19 条路径的逐步控制、域、实体盘、消息及篡改定位通过，实际总边数",total)
