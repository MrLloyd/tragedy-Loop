"""按 coverage/inputs.md 逐项给出输入，进程外比较，绝不从答案键反推选择。"""
from fixtures import convert, example
from verification.inputs import paths, ANSWERS, NAMES
import json, subprocess, sys, pathlib

def pick(g,k,**kw):
    return dict(pick=dict(group=g,arg={k:kw}))

def answers(m,alt):
    if alt and m=="BTX":
        yield ["医生","单"],"平民"
        return
    for item in ANSWERS[m].split():
        roles=item[1:].split("/")
        for side,r in zip(["表","里"] if len(roles)>1 else ["单"],roles):
            yield [NAMES[item[0]],side],r

class Client:
    def __init__(self,exe,env=None):
        self.p=subprocess.Popen([exe],env=env,encoding="utf8",stdin=subprocess.PIPE,stdout=subprocess.PIPE,cwd=pathlib.Path(exe).resolve().parent)
    def send(self,op,**args):
        self.p.stdin.write(json.dumps(dict(op=op,**args),ensure_ascii=False)+"\n")
        self.p.stdin.flush()
        return json.loads(self.p.stdout.readline())
    def call(self,op,**args):
        reply=self.send(op,**args)
        assert 'ok' in reply,(op,reply,args.get("label"))
        return reply["ok"]

def run(client,m,d,alt=False,g6=False,record=None):
    call=client.call
    config=convert(example(m,d))
    if g6: config.update(days=2,loops=1,title="连续两日禁密")
    start=i=call("initialize",config=config)["id"]
    labels=[]
    entries=[]
    a=dict(pc="leader",stack=[],loop=1,phase="开局")
    declared=iter(answers(m,alt))
    actor=config["calendar"][0]["actor"]
    sizes=[]
    while True:
        stack=a["stack"]
        job=stack[0].get("run",{}).get("job",{}) if stack else {}
        pos=job.get("name")
        phase=a["phase"]
        if pos=="放置":
            h=job["args"]
            if not h:
                g=["J"]
                cards=[["不安+1",1],["密谋+1" if g6 else "密谋+2",1],["横向移动",1]]
                targets=[actor,"医院","神社"] if not g6 else ["都市","医院","神社"]
                bad=pick(g,"play",cards=cards,targets=["学校"]*3)
                assert "error" in client.send("step",id=i,label=bad)
            else:
                k=int(h[0])
                g=[str((a["leader"]+k)%3)]
                special=m in ("BTX","BTX+") or m=="WM" and a["loop"]==1
                kind,target=[("不安+1",actor),("友好+1","神社"),("友好+2","女学生") if special else ("友好+1","学校")][k]
                if g6:
                    kind="禁止密谋" if g==["0"] else "友好+1"
                    target=["医院","学校","都市"][int(g[0])]
                cards=[[kind,1]]
                targets=[target]
                if k:
                    prev=labels[-1]["pick"]["arg"]["play"]["targets"]
                    assert "error" in client.send("step",id=i,label=pick(g,"play",cards=cards,targets=prev))
            label=pick(g,"play",cards=cards,targets=targets)
        else:
            domain=call("enabled",id=i)
            ls=domain["labels"]
            if not ls:
                assert domain["mode"]=="终局"
                break
            g=domain["group"]
            label=ls[0]
            if domain["mode"]=="选":
                sizes.append((pos or a["pc"],len(ls)))
                if pos=="轮初任意" and m=="HSA" and len(ls)==3:
                    label=pick(g,"choice",name="HSA.R3",args=["都市"])
                if pos=="任意" and phase=="6" and m=="WM" and a["loop"]==1:
                    l=next(v for v in ls if v["pick"]["arg"]["choice"]["args"]==["女学生","1","学校","","男学生"])
                    if any(r["name"]=="拒绝" for _,r in a["records"]):
                        assert not any(r["name"]=="完成" and r["args"][1]=="女学生" for _,r in a["records"])
                    else: label=l
                if pos=="拒绝": label=pick(g,"choice",name="拒绝",args=[])
                if pos=="C推理": label=pick(["2"],"choice",name="推理",args=["医生" if alt else "男学生"])
                if a["pc"]=="answer":
                    key,role=next(declared)
                    label=pick(g,"answer",key=key,role=role)
                assert label in ls,(pos,label,ls[:3])
        if record is not None:record.append(call("domain",id=i))
        item=call("step",id=i,label=label)
        i=item["id"]
        entries.append(item["entry"])
        labels.append(label)
        a=item["entry"]["after"]
        assert len(labels)<500
    state=call("state",id=i)
    assert state["log"]==entries
    other=call("replay",id=start,labels=labels)["id"]
    assert state==call("state",id=other)
    auto=call("expand",id=start,labels=[l for l in labels if l!="auto"])
    assert auto["labels"]==labels and call("state",id=auto["result"]["id"])==state
    assert call("successors",id=i,offset=0,size=1)==[]
    for seat in ["J","0","1","2"]:
        obs=call("observe",id=i,seat=seat)
        assert obs==call("observe",id=other,seat=seat)
        assert obs["messages"]==[[v["kind"],v["args"]] for e in entries for v in e["messages"] if seat in v["audience"]]
    winner=call("outcome",id=i)
    events=[v["args"] for e in entries for v in e["messages"] if v["kind"]=="事件"]
    if record is None:print(m,d,alt,len(labels),winner,events)
    if g6:
        assert len([l for l in labels if "禁止密谋" in str(l)])==2
        assert a["day"]==2
        assert all(w=="hand" for (_, (k,_)),w in a["board"]["zones"] if k=="禁止密谋")
        assert not a["board"]["tokens"] or all(t!=["医院","密"] for t,_ in a["board"]["tokens"])
    else:
        expected=(["2"] if alt else ["0","1"]) if m=="LL" else ["J"] if not d or alt else ["0","1","2"]
        assert winner==expected,(m,d,alt,winner)
    return config,labels,entries,sizes

if __name__=="__main__":
    app=Client(sys.argv[1] if len(sys.argv)>1 else ".lake/build/bin/forward.exe")
    run(app,"FS",0,g6=True)
    for spec in paths():
        run(app,*spec)
