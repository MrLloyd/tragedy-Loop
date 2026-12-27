"""测试台传输与会话。所有输入最终交给正式程序校验并执行。"""
import atexit
import json
import secrets

from .authoring import catalog, config, demo, edit_draft, slots
from .native import Engine
from .views import describe, public_view, seat, skills, who


def index(seq,i):
    if type(i)!=int or not 0<=i<len(seq):
        raise ValueError("选项已失效")
    return seq[i]


class Turn:
    def __init__(self, engine, ident, cfg, made=None):
        self.id=ident
        state=engine.call("state",id=ident)
        self.public,self.private=public_view(cfg,state["log"])
        now=state["now"]
        board=now["board"]
        faces=dict(board["roles"])
        # 初态的 G5.初始身份已完成 F2 的复制、转换。衍生卡没有独立的制作项。
        self.made=made if made is not None else {a["name"]:faces[a["name"]] for a in cfg["roster"]}
        projection=engine.project(now,list(faces))
        projected=projection["characters"]
        zones={area:[] for area in projection["areas"]}
        for entry in self.public["board"]:
            zones.setdefault(entry[1],[]).append(entry)
        self.public["publicAreas"]=[[name,rows] for name,rows in zones.items()]
        positions=dict(board["loc"])
        self.characters={}
        for name in faces:
            # 仅取剧作家可读的角色字段。牌区、暗置牌、LL 字母和控制栈不随状态下发。
            self.characters[name]=dict(
                **projected[name],
                made=self.made.get(name), loc=positions.get(name,"候场"), dead=name in board["dead"],
                tokens={k:n for (a,k),n in board["tokens"] if a==name},
                flags=[text for k,text in (("locked","不可移动"),("free","取消禁行"),("protection","从者保护"))
                       if name in now["limits"][k]])
        pc=now["pc"]
        self.winner=engine.call("outcome",id=ident) or []
        self.pc="终局" if self.winner else {
            "首队长":"选队长","五任意":"任意","九任意":"任意","六友好":"任意",
            "整组推理":"C推理"}.get(pc,pc)
        if self.pc=="C推理":
            self.domain=projection["deduction"]
            self.days=self.domain["days"]
            self.people=self.domain["people"]
        else:
            self.domain=engine.call("domain",id=ident)
        self.group=list(map(who,self.domain["group"]))
        if "hands" in self.domain:
            self.pc="放置"
            self.cards=list(dict.fromkeys(tuple(c) for hand in self.domain["hands"] for c in hand))
            self.targets=list(dict.fromkeys(z for row in self.domain["positions"] for z in row))

    def panel(self,page=0,skill=None,viewer=None):
        if type(page)!=int or page<0:
            raise ValueError("页码无效")
        # 单机跟随当前输入。共同输入也只投影一席私信，切席不展开整组。
        visible=self.group[:1] if viewer is None else [viewer]
        r=dict(self.public,pc=self.pc,winner=list(map(seat,self.winner)),options=[],page=page,
               viewer=visible[0] if visible else None,
               private={str(i):self.private[str(i)] for i in visible},group=self.group,
               discussion=list(map(who,self.domain["discussion"])))
        if r["viewer"]=="J":
            r["characters"]=self.characters
        if viewer is not None and viewer not in self.group:
            r.update(pc="终局" if self.winner else "等待",group=[],discussion=[],page=0)
            return r
        if self.pc=="放置":
            r.update(cards=[f"{k}  #{i}" for k,i in self.cards],targets=self.targets,
                     size=len(self.domain["hands"][0]))
        elif self.pc=="C推理":
            r.update(days=self.days,people=self.people)
        elif self.pc in ("轮初任意","任意","代用","妹妹内调"):
            r.update(skills(self.domain["labels"],skill,page))
        else:
            labels=self.domain["labels"]
            r.update(offset=18*page,more=len(labels)>18*(page+1),
                     options=[describe(l) for l in labels[18*page:18*(page+1)]])
        return r

    def label(self,req):
        if req["op"]=="pick":
            return index(self.domain["labels"],req["index"])
        if req["op"]=="cards" and self.pc=="放置":
            pairs=[(index(self.cards,i),z) for i,z in req["pairs"]]
            # 只恢复域中手牌的编码次序。找不到匹配时原样传递，由正式程序拒绝。
            ordered=pairs
            for hand in self.domain["hands"]:
                keys=list(map(tuple,hand))
                if sorted(keys)==sorted(c for c,_ in pairs):
                    ordered=sorted(pairs,key=lambda pair:keys.index(pair[0]))
                    break
            arg={"play":dict(cards=[list(c) for c,_ in ordered],targets=[z for _,z in ordered])}
        elif req["op"]=="answer" and self.pc=="C推理":
            arg={"choice":dict(name="推理",args=[req["answers"][str(d)] for d in self.days])}
        else:
            raise ValueError("当前操作不可用")
        return {"pick":dict(group=self.domain["group"],arg=arg)}


class Session:
    def __init__(self,multiplayer=False):
        self.multiplayer=multiplayer
        self.engine=None
        self.history=[]
        self.manual_at=None

    def close(self):
        if self.engine:
            self.engine.close()
            self.engine=None
        self.history.clear()

    def start(self,data):
        cfg=config(data)
        fresh=Engine()
        try:
            ident=fresh.call("initialize",config=cfg)["id"]
            turn=Turn(fresh,ident,cfg)
            preset=not self.multiplayer and cfg==config(catalog()["modules"][cfg["m"]]["sample"])
        except Exception:
            fresh.close()
            raise
        self.close()
        self.engine,self.cfg,self.preset=fresh,cfg,preset
        self.history.append(turn)
        self.manual_at=None

    def can_demo(self):
        return self.preset and self.manual_at is None and not self.history[-1].winner

    def handle(self,req):
        op=req["op"]
        viewer=None if self.multiplayer else req.get("viewer")
        if viewer is not None and viewer!="J" and not (type(viewer) is int and 0<=viewer<=2):
            raise ValueError("无此席位")
        if op=="catalog":
            return catalog()
        if op=="slots":
            return slots(req["m"],req["rules"],req["extras"])
        if op=="draft":
            return edit_draft(req)
        if op=="start":
            self.start(req["data"])
        elif op=="undo":
            if self.multiplayer or len(self.history)<2:
                raise ValueError("没有可撤回的操作")
            self.history.pop()
            if self.manual_at and len(self.history)<self.manual_at:
                self.manual_at=None
        elif op!="page":
            t=self.history[-1]
            if viewer is not None and viewer not in t.group:
                raise ValueError("请切换至当前输入席")
            if op=="demo":
                if not self.can_demo():
                    raise ValueError("当前不能按样例推进")
                label=demo(self.cfg["m"])[len(self.history)-1]
            else:
                label=t.label(req)
            while True:
                result=self.engine.call("expand",id=t.id,labels=[label])
                t=Turn(self.engine,result["result"]["id"],self.cfg,t.made)
                if not self.multiplayer or t.domain["mode"]!="抽":
                    break
                label=secrets.choice(t.domain["labels"])
            if self.multiplayer:
                self.history[:]=[t]
            else:
                self.history.append(t)
                if op!="demo" and self.manual_at is None:
                    self.manual_at=len(self.history)
        if self.multiplayer:
            return
        view=self.history[-1].panel(req.get("page",0) if op=="page" else 0,
                                   req.get("skill") if op=="page" else None, viewer)
        return dict(view,turn=len(self.history),preset=self.preset,canUndo=len(self.history)>1,
                    canDemo=self.can_demo() and view["pc"]!="等待")


_default=Session()
history=_default.history
atexit.register(_default.close)


def api(raw):
    try:
        return json.dumps(_default.handle(json.loads(raw)),ensure_ascii=False)
    except Exception as e:
        return json.dumps(dict(error=str(e) or "输入无效"))

