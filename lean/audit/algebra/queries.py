"""F3 查询核对。预期来自数学记录的定义及原始输入，每一条都从制作开始。"""
from pathlib import Path
import json
import subprocess

exe = Path(".lake/build/bin/algebra.exe").resolve()
seats = ["J","0","1","2"]

def query(*commands):
    text = "".join(json.dumps(r,ensure_ascii=False)+"\n" for r in commands)
    rows = subprocess.check_output([exe],input=text.encode()).decode().splitlines()
    assert len(rows)==len(commands)
    return [json.loads(r) for r in rows]

def examples():
    for name in ("FS","LL"):
        original = [json.loads(line) for line in Path(f"tests/{name}.jsonl").read_bytes().splitlines()]
        a,r,seen,out,s = [x["ok"] for x in query(*original,dict(op="state",id=1))]
        assert a["id"]==0 and r["id"]==1
        assert r["entry"]==s["log"][-1] and s["now"]==r["entry"]["after"]
        core=query(*original,dict(op="state",id=1,layout="core"))[-1]["ok"]
        assert core["now"]["raw"]==s["now"]
        assert core["now"]["leader"]==0
        assert all(a["after"]["raw"]==b["after"] for a,b in zip(core["log"],s["log"],strict=True))
        if name=="FS":
            assert core["now"]["pc"]=={"finish":{"who":["J"]}}
            assert out==["J"] and seen["messages"][-2]==["终局",["J"]]
        else:
            assert core["now"]["pc"]=="discuss" and core["now"]["letters"]=="ABC"
            assert out is None and seen["messages"][-1]==["字母",["A"]]
    for z,want in (("神社",True),("学校",False)):
        item = dict(op="compatible",moves=[["一",["医生","神社"]],["二",["医生",z]]])
        assert query(item)==[{"ok":want}]
    print("原 FS、LL JSON 行和同目标相容查询通过")

def prefix(config,labels):
    cmds = [dict(op="initialize",config=config),dict(op="expand",id=0,labels=labels),
            dict(op="state",id=1)]
    cmds.extend(dict(op="observe",id=1,seat=k) for k in seats)
    _,x,s,*views=[r["ok"] for r in query(*cmds)]
    assert s["now"]==s["log"][-1]["after"] and x["result"]["entry"]==s["log"][-1]
    assert x["labels"]==[e["label"] for e in s["log"]]
    previous,records,visible=None,[],{k:[] for k in seats}
    for i,e in enumerate(s["log"]):
        a=e["after"]
        b=a["board"]
        for key in ("loc","dead","meter","territory","tokens"):
            assert b[key]==a[key],(i,key)
        assert b["ex"]==[[j,z] for j,z in enumerate(a["attached"],1)]
        assert a["limits"]=={key:a[key] for key in ("blocked","locked","free","protection","origins","hermit","soldier")}
        assert a["records"][:len(records)]==records
        tasks=a["tasks"]
        assert all(0<=d["source"]<=i for d in tasks)
        assert [x["due"]["day"] for x in tasks if x["due"]["point"]=="日末"]==a["keyDusk"]+([a["day"]] if a["madNight"] else [])
        assert sum(d["payload"]["name"]=="希望" for d in tasks)==int(a["dueGrant"])
        assert sum(d["payload"]["name"]=="立即结束" for d in tasks)==int(a["eventEnd"])
        records=a["records"]
        if i and s["log"][i-1]["after"]["pc"]=="快照":
            previous=b
        assert a["prev"]==previous
        assert a["lock"]==(a["winners"] or None)
        assert bool(a["stack"])==isinstance(a["pc"],str)
        for m in e["messages"]:
            for k in m["audience"]:
                visible[k].append([m["kind"],m["args"]])
    for k,v in zip(seats,views,strict=True):
        assert visible[k]==v["messages"]
    return len(s["log"])

if __name__=="__main__":
    examples()
    cases=json.loads(Path("audit/isolated.json").read_bytes())["cases"]
    count=sum(prefix(c["config"],c["inputs"]) for c in cases)
    print(len(cases),"条完整路径",count,"步，F3 盘面、限制、历史、快照与逐席消息通过")
