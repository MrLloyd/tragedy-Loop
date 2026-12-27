"""使用原生程序产生的首两层边验证 F8 反例。另核对审阅清单和依赖中断。"""
from copy import deepcopy
from pathlib import Path
import json,sys
from Routes import Client
sys.path.insert(0,"audit")
from check import read_bindings,compare

def fibers(labels,edges):
    if not labels:raise ValueError("空域")
    for l in labels:
        values=[e for e in edges if e["label"]==l]
        if not values:raise ValueError("缺边")
        if any(v["after"]!=values[0]["after"] for v in values):raise ValueError("同标签异后继")
        if any(v["messages"]!=values[0]["messages"] for v in values):raise ValueError("同标签异消息")
    if any(e["label"] not in labels for e in edges):raise ValueError("额外输入")

def reject(reason,fn):
    try:fn()
    except ValueError as exc:
        assert reason in str(exc),exc
        print("拒绝",reason)
    else:raise AssertionError(reason)

def graph(app):
    c=json.loads(Path("tests/configs.json").read_text("utf8"))[0]
    for cfg,why in [(dict(c,special="单本"),"范围外"),(dict(c,m="MZ+"),"范围外"),
                    (dict(c,x=["FS.R5","FS.R6"]),"冲突"),({k:v for k,v in c.items() if k!="roster"},"缺输入")]:
        assert why in app.send("initialize",config=cfg)["error"]
    s=app.call("initialize",config=c)["id"]
    assert s==0
    labels=app.call("enabled",id=s)["labels"]
    children=app.call("successors",id=s,offset=0,size=5)
    assert len(labels)==len(children)==3
    fibers(labels,[v["entry"] for v in children])
    reject("空域",lambda:fibers([],[]))
    assert "error" in app.send("step",id=s,label="auto")
    i=children[0]["id"]
    auto=app.call("successors",id=i,offset=0,size=1)[0]["entry"]
    fibers(["auto"],[auto])
    for name in ["同标签异消息","同标签异后继"]:
        other=deepcopy(auto)
        if name.endswith("消息"):
            other["messages"].append(dict(kind="拒绝",args=["医生"],audience=["J","0","1","2"]))
        else:other["after"]["leader"]=1
        reject(name,lambda:fibers(["auto"],[auto,other]))

def missing():
    lock=json.loads(Path("audit/review.json").read_text("utf8"))
    text=Path("audit/bindings.tsv").read_text("utf8")
    bound,_=read_bindings(text)
    for key in ["Q1","Q2","Q3","+配","G3/61.1"]:
        reduced={k:v for k,v in bound.items() if k!=key}
        actual={k:v for k,v in lock.items() if not k.startswith("绑定/")}
        actual.update({"绑定/"+k:list(v) for k,v in reduced.items()})
        reject("绑定/"+key,lambda:compare(lock,actual))
    deps={k[3:]:d["deps"] for k,d in lock.items() if k.startswith("声明/")}
    def depends(target,start):
        work=[start]
        seen=set()
        while work:
            node=work.pop()
            if node==target:return True
            if node not in seen:
                seen.add(node)
                work.extend(deps.get(node,[]))
        return False
    for node in ["roleAt","correct","questionKeys","openingRequests","grants","fails"]:
        assert depends("Forward.Config.originalRole","Forward."+node),node
    assert depends("Forward.deaths","Forward.commit")
    assert depends("Forward.hospital","Forward.eventPart")

if __name__=="__main__":
    app=Client(".lake/build/bin/forward.exe")
    try:graph(app)
    finally:app.p.stdin.close();app.p.wait()
    missing()
