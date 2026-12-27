"""从合法制作开始重演 Q3 三日前缀、F4 同背不同面和 G8 嵌套选项及重复封锁。"""
import json
from itertools import product
from pathlib import Path
from Routes import Client,pick

def make():
    cfg=json.loads(Path("tests/configs.json").read_text("utf8"))[5]
    casts=[("医生","狼人","医院"),("职员","传谣人","都市"),("女学生","魔女","学校"),
           ("临时工","平民","都市"),("仙人","平民","医院")]
    return dict(cfg,d=0,days=3,y="HSA.R2",x=["HSA.R9","HSA.R12"],extra={"limit":1},
        roster=[dict(name=a,role=dict(front=r,back=None),origin=z,sources=[]) for a,r,z in casts],
        calendar=[dict(day=3,title="孤守",note="",event="HSA.E4",actor="临时工",secret="")])

def run(client):
    call=client.call
    cfg=make()
    i=start=call("initialize",config=cfg)["id"]
    inputs=[]
    def advance(label):
        nonlocal i
        inputs.append(label)
        i=call("expand",id=i,labels=[label])["result"]["id"]
        return call("state",id=i)["now"]
    def select(k,*args):
        d=call("enabled",id=i)
        opts=[l for l in d["labels"] if (arg:=l["pick"]["arg"]["choice"])["name"]==k and arg["args"]==list(args)]
        assert len(opts)==1,(k,args,d["labels"][:4])
        return advance(opts[0])
    def place(p,*pairs):
        domain=call("domain",id=i)
        targets=dict(pairs)
        hand=next(h for h in domain["hands"] if {a for a,_ in h}==set(targets))
        return pick([str(p)],"play",cards=hand,targets=[targets[a] for a,_ in hand])
    def leader(n):return pick(["0","1","2"],"leader",i=n)
    advance(leader(0))
    select("结束")
    for j in range(3):
        a="临时工？" if j else "临时工"
        label=place("J",("不安+1",a),("横向移动","医院"),("竖向移动","学校"))
        if j==0:
            alt=place("J",("不安+1",a),("竖向移动","医院"),("横向移动","学校"))
            altstate=call("step",id=i,label=alt)["id"]
            mainstate=call("step",id=i,label=label)["id"]
            for seat in ["J","0","1","2"]:
                assert (call("observe",id=mainstate,seat=seat)==call("observe",id=altstate,seat=seat))==(seat!="J")
        q=advance(label)
        assert q["day"]==j+1 and q["leader"]==j
        advance(place(j,("不安+1",a)))
        advance(place((j+1)%3,("友好+1" if j==2 else "友好+2","仙人")))
        advance(place((j+2)%3,("友好+1","医院")))
        if j==0:
            altflip=call("expand",id=altstate,labels=inputs[-3:])["result"]["id"]
            n=len(call("state",id=mainstate)["log"])
            for seat in ["J","0","1","2"]:
                assert call("observe",id=altflip,seat=seat)!=call("observe",id=i,seat=seat)
                for node,prior in [(i,mainstate),(altflip,altstate)]:
                    assert call("observe",id=node,seat=seat,length=n)==call("observe",id=prior,seat=seat)
            select("能力","职员","不安","都市","临时工")
        select("结束")
        if j==2:
            select("友好","仙人","1","医院","","都市")
            revived=select("复活","临时工")
            assert not revived["board"]["dead"]
        q=select("结束")
        if j<2:
            assert q["board"]["dead"]==["临时工"]
            select("结束")
    assert q["phase"]=="7"
    opts=call("enabled",id=i)["labels"]
    assert len(opts)==81
    assert opts==sum((call("page",id=i,offset=k,size=13) for k in range(0,81,13)),[])
    # 按原始的两套独立选择构造 729 份候选，先按同卡同地过滤，保留每个来源。
    sources=("临时工","临时工？")
    expected=set()
    for ds in product(("医院","神社","学校"),repeat=6):
        if ds[1:3]!=ds[4:6]:continue
        batch=[]
        for j,actor in enumerate(sources):
            for t,z in zip((sources[1-j],"职员","仙人"),ds[j*3:j*3+3]):
                batch.append(("HSA.E4/"+actor,t,z))
        expected.add(tuple(sorted(batch)))
    assert len(expected)==81
    for opt in opts:
        child=call("step",id=i,label=opt)
        moves=child["entry"]["after"]["stack"][0]["submit"]["batch"]["moves"]
        assert len(moves)==6 and len({(m["card"],m["dest"]) for m in moves})==4
        expected.remove(tuple(sorted((m["source"],m["card"],m["dest"]) for m in moves)))
        choices=[m for m in child["entry"]["messages"] if m["kind"]=="选择"]
        assert len(choices)==2
        for m,src in zip(choices,sources):
            assert m["audience"]==["J"]
            assert m["args"]==[move["dest"] for move in moves if move["source"]=="HSA.E4/"+src]
    assert not expected
    assert i!=start
    replay=call("expand",id=start,labels=inputs)["result"]["id"]
    assert call("state",id=i)==call("state",id=replay)
    print("三日 Q3 前缀及四席暗置与翻开通过，81 个后继")

def event_prefix(client, module):
    call=client.call
    cfg=next(c for c in json.loads(Path("tests/configs.json").read_text("utf8")) if c["m"]==module)
    code,name={"MC":("MC.E6","封锁"),"MZ":("MZ.E11","阴谋活动"),"AHR":("AHR.E7","空想事件")}[module]
    actors=["医生","护士"] if module=="MC" else ["医生"]
    if module=="MC":
        cfg["roster"].append(dict(name="护士",role=dict(front="平民",back=None),origin="医院",sources=[]))
    cfg.update(d=0,loops=1,days=len(actors),calendar=[
        dict(day=j+1,title=name,note="",event=code,actor=a,secret="") for j,a in enumerate(actors)])
    start=i=call("initialize",config=cfg)["id"]
    inputs=[]
    def advance(label):
        nonlocal i
        inputs.append(label)
        i=call("expand",id=i,labels=[label])["result"]["id"]
    def place(owner,pairs):
        cards=[[a,n] for a,n,_ in pairs]
        targets=[z for _,_,z in pairs]
        advance(pick([str(owner)],"play",cards=cards,targets=targets))
    def end():
        opts=call("enabled",id=i)["labels"]
        stop=[l for l in opts if l["pick"]["arg"].get("choice",{}).get("name")=="结束"]
        assert len(stop)==1,(module,opts[:3])
        advance(stop[0])
    advance(pick(["0","1","2"],"leader",i=0))
    end()
    for j,a in enumerate(actors):
        if module=="MC":
            place("J",[("不安+1",1,a),("不安+1",2,actors[1-j]),("横向移动",1,"学校")])
        else:
            place("J",[("不安+1",1,"神社"),("密谋+2",1,a),("横向移动",1,"护士" if module=="AHR" else "学校")])
        place(j,[("不安+1",1,a)])
        place((j+1)%3,[("友好+1",1,"学校")])
        place((j+2)%3,[("友好+1",1,"神社")])
        end()
        end()
        if module=="MC":
            for seat in ("J","0","1","2"):
                ms=call("observe",id=i,seat=seat)["messages"]
                assert ms.count(["事件",[name,"发生"]])==j+1,ms[-6:]
                assert ms.count(["封锁",["医院"]])==j+1,ms[-6:]
                assert ms.count(["无现象",[name]])==j,ms[-6:]
            if j==0:end()
        else:
            opts=call("enabled",id=i)["labels"]
            expected=["失踪"] if module=="MZ" else ["次元歪曲","遗失物"]
            assert opts==[pick(["J"],"choice",name="事件参数",args=["J",x,";"]) for x in expected],opts[:5]
            for label in opts:
                call("step",id=i,label=label)
            excluded="连续杀人" if module=="MZ" else "冲动杀人"
            bad=pick(["J"],"choice",name="事件参数",args=["J",excluded,";"])
            assert "error" in client.send("step",id=i,label=bad)
    state=call("state",id=i)
    replay=call("expand",id=start,labels=inputs)
    assert call("state",id=replay["result"]["id"])==state
    print(code,"合法前缀",len(state["log"]),"步")

if __name__=="__main__":
    app=Client(".lake/build/bin/forward.exe")
    try:
        run(app)
        for module in ("MZ","AHR","MC"):
            event_prefix(app,module)
    finally:app.p.stdin.close();app.p.wait()
