"""控制器只选择标签，核对外部 JSON 和 Lean 内求值。"""
import json
from pathlib import Path
import subprocess

configs=json.loads(Path("tests/configs.json").read_text("utf8"))
proc=subprocess.Popen([".lake/build/bin/forward.exe"],encoding="utf8",stdin=subprocess.PIPE,stdout=subprocess.PIPE)


def send(op,fail=False,**kw):
    proc.stdin.write(json.dumps(dict(op=op,**kw),ensure_ascii=False)+"\n")
    proc.stdin.flush()
    r=json.loads(proc.stdout.readline())
    assert set(r)==({"error"} if fail else {"ok"}),r
    return r["error" if fail else "ok"]


def at(i,op,**kw):
    return send(op,id=i,**kw)


def labels(i):
    return at(i,"enabled")["labels"]


def walk(i,ls):
    for l in ls:
        i=at(i,"step",label=l)["id"]
    return i


def compare(i,route,expected):
    t=walk(i,route)
    other=at(i,"replay",labels=route)["id"]
    assert at(t,"state")==at(other,"state")==expected
    for seat in ("J","0","1","2"):
        assert at(t,"observe",seat=seat)==at(other,"observe",seat=seat)
    return t


def main():
    internal=subprocess.check_output(["lake","env","lean","--run","tests/Protocol.lean"],encoding="utf8")
    for c,line in zip(configs,internal.splitlines(),strict=True):
        i=send("initialize",config=c)["id"]
        assert send("validate",config=c)
        big=2**140+1
        v=send("initialize",config=dict(c,days=big))["id"]
        assert at(v,"observe",seat="0")["initial"]["days"]==big
        send("initialize",fail=True,config=dict(c,seats=2))
        if c["m"]=="LL":
            send("initialize",fail=True,config=dict(c,d=0))
        else:
            send("initialize",fail=True,config={k:v for k,v in c.items() if k!="d"})
        ls=labels(i)
        page=at(i,"successors",offset=0,size=1)+at(i,"successors",offset=1,size=3)
        assert [x["entry"]["label"] for x in page]==ls and len(ls)==3
        for child,l in zip(page,ls):
            assert at(child["id"],"state")==at(walk(i,[l]),"state")
        illegal={"pick":dict(ls[0]["pick"],group=["J"])}
        at(i,"step",label=illegal,fail=True)
        assert not at(i,"state")["log"]
        start=[ls[0],"auto"]
        s=walk(i,start)
        assert at(i,"replay",labels=start+["auto"],fail=True).startswith("2 ")
        if c["m"]=="LL":
            assert len(labels(s))==6
            a,b=labels(s)[:2]
            t=compare(i,start+[a],json.loads(line))
            u=walk(s,[b])
            for seat in ("J","0","1","2"):
                before=at(s,"observe",seat=seat)
                for state,order in [(t,"ABC"),(u,"ACB")]:
                    assert at(state,"observe",seat=seat,length=2)==before
                    want=[] if seat=="J" else [["字母",[order[int(seat)]]]]
                    assert at(state,"observe",seat=seat)["messages"]==before["messages"]+want
            at(s,"step",label={"draw":{"order":"AAB"}},fail=True)
            assert at(walk(t,["auto"]),"enabled")["mode"]=="自动"
        else:
            route=start+[labels(s)[1],"auto"]
            q=walk(i,route)
            if c["m"]=="FS":
                assert len(labels(q))==36
            answer=next(l for l in labels(q) if l["pick"]["arg"]["answer"]==dict(role="平民",key=["医生","表" if c["m"]=="AHR" else "单"]))
            t=compare(i,route+[answer,"auto"],json.loads(line))
            assert not labels(t) and at(t,"outcome")==["J"]
            assert at(t,"observe",seat="0")["messages"][-3:]==[["判定",["错误"]],["终局",["J"]],["盘面",["阶段","=","终局",";"]]]
        if c["m"] in ("FS","LL"):
            data=[dict(op="initialize",config=c),dict(op="replay",id=0,labels=start+[a] if c["m"]=="LL" else route+[answer,"auto"]),
                  dict(op="observe",seat="0",id=1),dict(op="outcome",id=1)]
            path=Path("tests")/(c["m"]+".jsonl")
            content="".join(json.dumps(r,ensure_ascii=False)+"\n" for r in data)
            if path.exists():
                assert path.read_text("utf8")==content
            else:
                path.write_text(content,"utf8")
        print(c["m"],"通过")


try:
    main()
finally:
    proc.stdin.close()
    proc.wait()
