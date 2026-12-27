"""数学 5、6、8–9、11–13、17、19 和引擎 1、3–5、11、15。只从制作和合法前缀派生状态。"""
import json
from pathlib import Path
from review_flow import ask, pick, play

seats = ["J","0","1","2"]
leaders = [pick(seats[1:],"leader",i=i) for i in range(3)]
vote = [pick(seats[1:],"vote",giveUp=b) for b in [False,True]]


def initial(cfg):
    return dict(op="initialize",config=cfg)


def observe(i,n=None):
    more = {} if n is None else {"length":n}
    return [dict(op="observe",id=i,seat=p,**more) for p in seats]


def setup(configs):
    for c in configs:
        m = c["m"]
        for d in ([None] if m == "LL" else [0,1]):
            cfg = c if d is None else dict(c,d=d)
            begin,menu,*rest = ask(initial(cfg),dict(op="enabled",id=0),*observe(0),
                *(dict(op="step",id=0,label=x) for x in leaders + ["auto",pick("J","leader",i=1)]))
            assert begin["ok"]["id"] == 0 and menu["ok"]["labels"] == leaders
            assert menu["ok"]["discussion"] == seats[1:]
            for p,result in zip(seats,rest[:4],strict=True):
                v = result["ok"]["initial"]
                assert v["d"] == d and v["m"] == m and not result["ok"]["messages"]
                if p == "J":
                    assert v["secret"]["x"] == c["x"] and v["secret"]["roster"] == c["roster"]
                else:
                    assert v["secret"] is None and set(v).isdisjoint(["x","y","roster","extra"])
                if m in ("BTX","BTX+"):
                    k = int(m == "BTX+")
                    assert len(c["x"]) == 2 and len(v["rules"])-5 == 7+k and len(v["incidents"]) == 9+2*k
            for i,row in enumerate(rest[4:7]):
                e = row["ok"]["entry"]
                assert e["after"]["d"] == d and e["messages"] == [
                    dict(kind="盘面",audience=seats,args=["队长","=",str(i),";"])]
            assert rest[-2:] == [{"error":"非法标签"}]*2
    fs = configs[0]
    def omit(cfg,k):
        return {name:v for name,v in cfg.items() if name!=k}
    rejects = [(dict(fs,x=["FS.R4","FS.R5"]),"冲突 Y/X"),(omit(fs,"roster"),"缺输入 roster"),
               (dict(fs,special="单本新增条款"),"范围外"),(dict(fs,m="MZ+"),"范围外")]
    rejects.extend((omit(c,"d"),"缺输入 d") for c in configs[:-1])
    rejects.extend((dict(configs[-1],d=i),"冲突 F9") for i in [0,1])
    assert ask(*(initial(c) for c,_ in rejects)) == [dict(error=e) for _,e in rejects]
    print("九配置开局和逐席首次观察、三条队长边、14 种制作拒绝")


def solitary():
    for m,role in [("BTX+","BTX+.I9"),("BTX","BTX.I8"),("FS","FS.I6")]:
        rows = [["医生","医院"],["护士","医院"],["男学生","医院"]]
        results = ask(*(dict(op="solitude",scope=m,holder="医生",living=rows[:n]) for n in (1,2,3)))
        assert [t["ok"] for t in results] == [None,[m,role,"医生","护士"],None]
    print("三种作用域独处 1、2、3 人代入")


def votes(fs):
    for d in [0,1]:
        close,menu,*branches = ask(initial(dict(fs,d=d)),dict(op="enabled",id=0),
            dict(op="step",id=0,label=leaders[0]),dict(op="step",id=1,label="auto"),
            dict(op="enabled",id=2),*(dict(op="step",id=2,label=x) for x in vote))
        assert "ok" in close and menu["ok"]["labels"] == leaders
        if d:
            assert branches[2]["ok"]["labels"] == vote
            assert [row["ok"]["entry"]["after"]["pc"] for row in branches[-2:]] == ["复原","决战准备"]
        else:
            assert branches[2]["ok"]["labels"] == ["auto"]
            assert branches[-2:] == [{"error":"商议 标签形状错误"}]*2
    print("开放时未一致和一致分流，关闭时不接受投票")


def hidden(fs):
    base = [leaders[0],pick("J","choice",name="结束",args=[])]
    cards = ["不安+1","密谋+2","横向移动"]
    pairings = [["医生","医院","神社"],["医院","医生","神社"]]
    players = [play("0",["不安+1"],["医生"]),play("1",["友好+1"],["神社"]),play("2",["友好+1"],["学校"])]
    private,public = [],[]
    for targets in pairings:
        labels = base + [play("J",cards,targets)] + players
        rows = ask(initial(dict(fs,d=0)),dict(op="expand",id=0,labels=labels),
                   dict(op="state",id=1),dict(op="expand",id=0,labels=labels[:3]),
                   dict(op="domain",id=2),dict(op="step",id=2,label=players[0]),
                   dict(op="domain",id=3),dict(op="step",id=3,label=play("1",["友好+1"],["医生"])))
        log = rows[2]["ok"]["log"]
        i = next(i+1 for i,e in enumerate(log) if e["after"]["pc"] == "翻开")
        assert rows[4]["ok"]["discussion"] == rows[6]["ok"]["discussion"] == []
        assert ["医生"] in rows[4]["ok"]["positions"] and ["医生"] not in rows[6]["ok"]["positions"]
        assert "error" in rows[7]
        views = ask(initial(dict(fs,d=0)),dict(op="expand",id=0,labels=labels),
            *observe(1,i),*observe(1,i+1),dict(op="replay",id=0,labels=[e["label"] for e in log[:i]]),*observe(2))
        assert views[2:6] == views[-4:]
        private.append([x["ok"]["messages"] for x in views[2:6]])
        public.append([x["ok"]["messages"] for x in views[6:10]])
    assert private[0][1:] == private[1][1:] and private[0][0] != private[1][0]
    assert all(x != y for x,y in zip(*public))
    print("同地换两张暗面，翻开前仅 J 区分，翻开后四席区分，截回重放一致")


if __name__ == "__main__":
    configs = json.loads(Path("tests/configs.json").read_bytes())
    setup(configs)
    solitary()
    votes(configs[0])
    hidden(configs[0])
