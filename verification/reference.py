"""只展开 blind-first、blind-second 的有限轨迹。仅共用值类型，不调用引擎算子。"""

from dataclasses import dataclass, replace
from itertools import permutations, product

from forward.algebra import Request as R
from forward.config import Config
from forward.engine import Label
from forward.events import Event
from forward.friendly import Use
from forward.observe import Message
from forward.optional import Option
from forward.state import (
    Board,
    Control,
    Edge,
    Frame,
    History,
    Position,
    Snapshot,
    State,
)
from forward.values import B, Card, Frozen, H, J, P, freeze

from .catalog import constants
from .inputs import ANSWERS, NAMES, example

# 独立复算中每张卡的原槽，0 为填充平民。AHR 成对槽仍只占一张。
SLOTS = {
    "FS": (5, 1, 5, 0),
    "BTX": (2, 11, 0),
    "BTX+": (2, 11, 0),
    "MZ": (2, 6, 7, 7),
    "MC": (7, 5, 7, 9, 9),
    "HSA": (7, 3, 12, 12, 3),
    "WM": (4, 4, 4, 8, 8, 9),
    "AHR": (4, 4, 7, 4, 7, 9, 9),
    "LL": (8, 3, 3, 8, 8, 12),
}
D5 = {
    "FS": (("职员", "密", "职员 都市"), ("男学生", "不安", "男学生 女学生")),
    "BTX": (("职员", "不安", "职员"), ("BTX.R11", "密", B)),
    "BTX+": (("职员", "不安", "职员"), ("BTX+.R11", "密", B)),
    "MZ": (("MZ.R6", "密", "都市"), ("男学生", "不安", "男学生 女学生")),
    "MC": (("职员", "密", "职员 都市"),),
    "HSA": (("男学生", "不安", "男学生 女学生 班长"),),
    "WM": (
        ("刑警", "密", "刑警 职员 都市"),
        ("巫女", "不安", "巫女"),
        ("男学生", "不安", "男学生 女学生"),
        ("WM.R9", "密", B),
    ),
    "AHR": (("男学生", "不安", "男学生 女学生"),),
    "LL": (("男学生", "密", "男学生 女学生 班长 学校"), ("刑警", "不安", "职员 刑警")),
}


def private(owner, k, v):
    return Message(frozenset({owner}), k, v)


def start(m, d):
    raw = freeze(example(m, d))
    sec = raw["sec"]
    cards = sec["roster"]
    origins = sec["origins"]
    src = Frozen(
        (a, ((f"{m}.R{i}", 1),) if i else ()) for a, i in zip(cards, SLOTS[m], strict=True)
    )
    sec = sec.override({"roster": frozenset(cards)})
    roles = sec["roles"]
    if m == "BTX+":
        roles = roles.override({"女学生": "因果残片"})
    c = Config(raw["pub"], sec, roles, src, origins, (sec["y"], *sec["x"]))
    zone = {Card(J, "不安+1", 2): "库存"}
    for owner in (J, 0, 1, 2):
        names = "横向移动 竖向移动 "
        names += (
            "斜向移动 禁止友好 不安+1 不安-1 禁止不安 密谋+1 密谋+2"
            if owner == J
            else "禁止移动 友好+1 友好+2 不安+1 不安-1 禁止密谋"
        )
        if m == "AHR":
            names += " 友好+1" if owner == J else " 不安+2"
        zone.update({Card(owner, k): "库存" for k in names.split()})
    x = 0 if m in {"MC", "WM", "AHR"} else None
    b = Board(
        Frozen(dict.fromkeys(cards, "候场")),
        origins,
        roles,
        Frozen(zone),
        x,
        None,
        Frozen(dict.fromkeys("ABC", "库存") if m == "LL" else {}),
    )
    return State(c, Position(1, 0, "开局", None), b, History(), Control((Frame("选队长"),)))


def panel(s):
    # 限这十九局，无移除、领地、死亡标记、除外和沟通，所有非零实枚均可见。
    p, b = s.p, s.b
    v = {"轮": p.loop, "日": p.day, "阶段": p.phase, "队长": p.leader}
    v.update({("角色", a): (z, a in b.dead) for a, z in b.loc.items() if z != "候场"})
    v.update({("实物", *k): n for k, n in b.n.items()})
    if b.x is not None:
        v["EX"] = b.x
    if s.c.module == "AHR":
        v["世界"] = b.x
    for key, z in b.ex.items():
        if type(key) is int and z != "库存":
            v["附着", z] = 1
    for card, where in b.zone.items():
        if where == "已用":
            v["已用", card.owner, card.kind] = 1
        if isinstance(where, tuple):
            v["放置", card.owner, where[1]] = card.kind if where[0] == "明置" else "背"
    return v


@dataclass(frozen=True)
class Placement:
    hand: frozenset
    targets: frozenset
    count: int


class Transcript:
    def __init__(self, m, d, alt):
        self.m = m
        self.d = d
        self.alt = alt
        self.s = start(m, d)
        self.initial = self.s
        self.domains = []
        raw = constants()
        self.names = {
            k: tuple(
                row[3 if k == "R" else 2] for key, row in raw.items() if key.startswith(m + "." + k)
            )
            for k in "RIE"
        }
        self.seen = {i: [("初见", (self.s.c.pub, Frozen(self.names)))] for i in P}
        self.seen[J].append(("秘密表", self.s.c.sec))
        self.actor = "班长" if m == "HSA" else "医生"

    def emit(
        self,
        pc,
        *nxt,
        who=(),
        value=None,
        domain=(None,),
        secret=False,
        phase=None,
        p=None,
        b=None,
        h=None,
        demands=None,
        winner=None,
        msg=(),
        rec=(),
        grants=(),
    ):
        s = self.s
        assert s.q.stack[0].pc == pc, (pc, s.q.stack)
        p = replace(s.p, phase=phase) if phase is not None else p or s.p
        stack = tuple(Frame(t) if isinstance(t, str) else t for t in nxt)
        if pc != "步骤尾" or not s.q.demands:
            stack += s.q.stack[1:]
        q = Control(
            stack,
            (),
            s.q.demands if demands is None else frozenset(demands),
            None,
            frozenset(winner) if winner else None,
        )
        v = State(s.c, p, b or s.b, h or s.h, q)
        mode = "选" if who else "抽" if pc == "字母" else "τ"
        label = Label(mode, frozenset(who), value)
        discuss = (
            H
            if s.p.phase in ("开局", "商议")
            else s.h.eligible
            if s.p.phase == "答题"
            else frozenset()
        )
        self.domains.append((mode, label.group, discuss, domain))
        if secret:
            msg = (Message(label.group, "选择", value),) + msg
        before, after = panel(s), panel(v)
        diff = {k: after[k] for k in after if k not in before or after[k] != before[k]}
        diff.update(dict.fromkeys(before.keys() - after.keys(), "撤下"))
        for a, t, n in grants:
            diff["授予", a, t] = n
        new = q.demands - s.q.demands
        if "主人公死亡" in new:
            diff["主人公死亡"] = True
        elif "失败" in new and "主人公死亡" not in q.demands:
            diff["失败"] = True
        elif pc == "轮末" and "主人公死亡" in s.q.demands and any(k == "轮末失败" for k, *_ in rec):
            # 此前的死时失败未公开，不能挡住独立轮末原因。
            diff["失败"] = True
        if winner:
            diff["胜者"] = q.winner
        if self.m == "AHR" and v.b.x != s.b.x:
            msg += (
                private(
                    J,
                    "身份变化",
                    Frozen({a: r[v.b.x] for a, r in s.c.roles.items() if isinstance(r, tuple)}),
                ),
            )
        public = (Message(P, "盘面", Frozen(diff)),) if diff else ()
        messages = msg + public if winner or pc == "事件" else public + msg
        # 按本组复算路径的结果推导协议分组。死亡或失败在盘面差分中占独立公告。
        if pc in ("提交", "轮末"):
            group = ["盘面"] if diff.keys() - {"主人公死亡", "失败"} else []
            group.extend(k for audience, k, _ in msg if audience == P and k == "揭示")
            group.extend(k for k in ("主人公死亡", "失败") if k in diff)
            if len(group) >= 2:
                messages = (Message(P, "同时", tuple(group)),) + messages
        changed = Frozen(
            (k, getattr(v, k)) for k in ("p", "b", "h", "q") if getattr(v, k) != getattr(s, k)
        )
        e = Edge(label, messages, changed, rec, s.p, s.q.stack[0])
        self.s = replace(v, log=s.log + (e,))

    def batch(self, source, req=(), done=(), rec=(), remaining=(), board=None):
        s = self.s
        return Frame(
            "提交", source, (done, (), rec), (s.p, board or s.b, len(s.log)), tuple(req), remaining
        )

    def settle(
        self, *, b=None, demands=None, dead=(), child=None, completion_child=None, cut=False
    ):
        # G4 展开一个效果、可选的即时强制和来源尾。这些输入的触发深度不超过一层。
        f = self.s.q.stack[0]
        done, _, records = f.args
        msg = ()
        if f.source[0] in ("轮初", "触发", "阶段强制") and f.requests:
            msg = (private(J, "幕后效果", frozenset((r.source, r.kind) for r in f.requests)),)
        records += tuple(("死亡", a) for a in dead)
        if b and b.x is not None and b.x > self.s.b.x:
            records += (("槽上升", self.s.b.x, b.x),)
        tail = replace(f, pc="来源尾", committed=True)
        self.emit(
            "提交",
            *((child[0],) if child else ()),
            tail,
            b=b,
            demands=demands,
            msg=msg,
            rec=records,
        )
        if child:
            self.settle(**child[1])
        if cut:
            self.emit("来源尾", Frame("随后", f.source, remaining=f.remaining))
            self.emit("随后", rec=(("中断", f.source),))
        elif done:
            self.emit("来源尾", replace(tail, pc="完成后", completed=True), rec=done)
            self.emit("完成后", *((completion_child[0],) if completion_child else ()))
            if completion_child:
                self.settle(**completion_child[1])
        else:
            self.emit("来源尾")

    def end_step(self):
        if self.s.q.demands:
            # 步骤退出丢弃原来的阶段续点。
            self.emit("步骤尾", "轮末", phase="轮末")
        else:
            self.emit("步骤尾")

    def opening(self):
        m = self.m
        s = self.s
        loop = s.p.loop
        if m == "LL":
            letters = tuple("ABC")
            self.emit(
                "字母",
                "商议",
                value=letters,
                domain=tuple(permutations("ABC")),
                b=replace(s.b, ex=Frozen(zip(letters, range(3)))),
                h=replace(s.h, letters=letters),
                msg=tuple(private(i, "字母", x) for i, x in enumerate(letters)),
            )
        opts = (
            dict(who=H, value="未一致", domain=("一致放弃", "未一致"), secret=True)
            if self.d
            else {}
        )
        self.emit("商议", "复原", p=replace(s.p, day=1, phase="复原"), **opts)
        s = self.s
        zone = dict.fromkeys(self.initial.b.zone, "手中")
        grants = []
        if m == "AHR":
            zone[Card(J, "绝望+1")] = "库存" if loop == 2 else "手中"
            if loop == 1:
                grants.append((J, "绝望+1", 1))
        if m == "LL" or m == "BTX+" and loop == 2:
            for i in range(3):
                grants.append((i, "希望+1", 1))
                zone[Card(i, "希望+1")] = "手中"
        hands = tuple(
            private(i, "手牌", frozenset(k for k in zone if k.owner == i and zone[k] == "手中"))
            for i in (0, 1, 2, J)
        )
        base = self.initial.b
        b = replace(
            base, loc=base.origin, zone=Frozen(zone), ex=s.b.ex, x=s.b.x if m == "WM" else base.x
        )
        actors = frozenset(b.loc)
        self.emit(
            "复原",
            "轮初强制",
            phase="轮初",
            b=b,
            h=replace(s.h, appeared=actors),
            msg=hands,
            rec=tuple(("登场", a) for a in sorted(actors)),
            demands=(),
            grants=grants,
        )
        req = ()
        if loop == 2 and m in ("FS", "BTX", "BTX+"):
            src, k, n = (
                (("医生", "亲友"), ("医生", "友"), 1)
                if m == "FS"
                else (("因果线", "女学生"), ("女学生", "不安"), 2)
            )
            req = (R(src, "加", k, n),)
            b = replace(b, n=Frozen({k: n}))
        self.emit("轮初强制", self.batch(("轮初",), req), "步骤尾", "轮初任意")
        self.settle(b=b)
        self.end_step()
        opts = ("结束",)
        if m == "HSA":
            x = ("HSA.R3", "都市")
            opts += (("HSA.R12", "学校"),)
            f = self.batch(
                (x[0], len(self.s.log)), (R((x[0],), "EX", 1, x[1]),), (("完成", J, x[0], 1, None),)
            )
            self.emit(
                "轮初任意",
                f,
                "步骤尾",
                "轮初任意",
                who={J},
                domain=opts + (x,),
                value=x,
                secret=True,
            )
            self.settle(b=replace(b, ex=Frozen({1: "都市"})))
            self.end_step()
        self.emit("轮初任意", "登场", phase=1, who={J}, domain=opts, value="结束", secret=True)
        self.emit("登场", "日初")
        choice = (
            dict(who={0}, domain=("放弃", *actors), value="放弃", secret=True)
            if m == "WM" and loop == 2
            else {}
        )
        self.emit("日初", "开始放置", **choice)
        self.emit("开始放置", "放置", phase=2)

    def actions(self):
        m = self.m
        a = self.actor
        p = self.s.p
        special = m in ("BTX", "BTX+") or m == "WM" and p.loop == 1
        target = frozenset(B) | self.s.c.roster
        for i in range(-1, 3):
            actor = J if i == -1 else (i + p.leader) % 3
            b = self.s.b
            hand = frozenset(c for c, z in b.zone.items() if c.owner == actor and z == "手中")
            if actor == J:
                placed = {
                    Card(J, "不安+1"): a,
                    Card(J, "密谋+2"): "医院",
                    Card(J, "横向移动"): "神社",
                }
            else:
                name, pos = (
                    ("不安+1", a),
                    ("友好+1", "神社"),
                    ("友好+2", "女学生") if special else ("友好+1", "学校"),
                )[i]
                placed = {Card(actor, name): pos}
            zone = b.zone.override({k: ("暗置", z, target) for k, z in placed.items()})
            self.emit(
                "放置",
                Frame("翻开") if i == 2 else Frame("放置", args=(i + 1,)),
                who={actor},
                value=Frozen(placed),
                domain=Placement(hand, target, len(placed)),
                secret=True,
                b=replace(b, zone=zone),
                phase=4 if i == 2 else 3,
            )
            if i >= 0:
                target -= set(placed.values())
        zone = Frozen((c, ("明置", *z[1:]) if isinstance(z, tuple) else z) for c, z in zone.items())
        b = replace(b, zone=zone)
        self.emit("翻开", "方向", b=b)
        self.emit("方向", self.batch(("G6", "移动")), "邪教徒")
        self.settle()
        v = (("女学生", None, frozenset()),)
        opts = dict(who={J}, value=v, domain=(v,), secret=True) if m == "WM" else {}
        self.emit("邪教徒", Frame("增加", args=(frozenset(),)), **opts)
        changes = {(a, "不安"): 2, ("医院", "密"): 2}
        if special:
            changes["女学生", "友"] = 2
        req = []
        for obj, k in sorted(changes):
            if k == "不安":
                for owner in (J, p.leader):
                    req.append(R(("G6", Card(owner, "不安+1")), "加", (obj, k), 1))
            else:
                card = Card(J, "密谋+2") if k == "密" else Card(2, "友好+2")
                req.append(R(("G6", card), "加", (obj, k), 2))
        self.emit("增加", self.batch(("G6", "增加"), req), Frame("减少", args=(frozenset(),)))
        b = replace(b, n=b.n.override(changes))
        self.settle(b=b)
        self.emit("减少", self.batch(("G6", "减少")), "回收")
        self.settle()
        zone = zone.override(
            {
                c: ("已用" if c.kind in ("密谋+2", "友好+2") else "手中")
                for c, z in zone.items()
                if isinstance(z, tuple)
            }
        )
        self.emit("回收", "阶段强制", phase=5, b=replace(b, zone=zone))

    def skills(self, phase):
        kill = phase == 9 and self.m == "AHR"
        req = (R(("男学生", "杀人狂"), "死亡", "女学生"),) if kill else ()
        done = (("完成", J, "男学生", "杀人狂", None),) if kill else ()
        self.emit("阶段强制", self.batch(("阶段强制", phase), req, done), "步骤尾", "任意")
        if kill:
            self.settle(b=replace(self.s.b, dead=frozenset({"女学生"})), dead=("女学生",))
        else:
            self.settle()
        self.end_step()
        menu = ["结束"]
        owner = self.s.p.leader if phase == 6 else J
        if phase == 5:
            for a, name, items in D5[self.m]:
                menu.extend(
                    Option(a, name, (t,))
                    for t in (items.split() if isinstance(items, str) else items)
                )
        if phase == 6 and self.m == "WM" and self.s.p.loop == 1:
            use = Use("女学生", 1, ("男学生",))
            menu.append(use)
            key = (len(self.s.log), 0, use)
            public = ("女学生", 1, ("男学生",))
            self.emit(
                "任意",
                Frame("拒绝", key, (False,)),
                "步骤尾",
                "任意",
                who={0},
                value=use,
                domain=tuple(menu),
                msg=(Message(P, "友好声明", public), private(0, "参数", use.params)),
                rec=(("声明", key, public),),
            )
            self.emit(
                "拒绝",
                b=replace(self.s.b, x=1),
                msg=(Message(P, "拒绝", "女学生"),),
                rec=(("拒绝", key), ("槽上升", 0, 1)),
            )
            self.end_step()
        self.emit(
            "任意",
            {5: "阶段强制", 6: "事件", 9: "日末出口"}[phase],
            who={owner},
            value="结束",
            domain=tuple(menu),
            secret=True,
            phase={5: 6, 6: 7, 9: 9}[phase],
        )

    def event(self):
        m = self.m
        a = self.actor
        s = self.s
        l = s.p.loop
        code = s.c.sec["events"][1][0]
        w = s.c.pub["calendar"][1][0]
        name = "伪造事件" if m == "MZ" else w
        key = ("发生", (m, 1, code), (a,), w, l, l)
        start = len(s.log) + 1
        e = Event(code, (a,), (name,), l == 1, True, start)
        b = replace(s.b, x=1) if m == "MC" else s.b
        self.emit(
            "事件",
            Frame("效果", args=(e,)),
            Frame("现象", args=(e,)),
            "步骤尾",
            "事件尾",
            b=b,
            msg=(Message(P, "事件", (w, True)), private(J, "发生依据", key)),
            rec=(key,),
        )
        src = (code, a, start)
        req = []
        rec = ()
        deaths = ()
        demands = set()
        if m == "HSA":
            req.append(R(src, "EX", 2, a))
            b = replace(b, ex=Frozen({1: "都市", 2: a}))
        elif m == "AHR":
            rec = (("世界移动",),)
        else:
            if m != "MZ":
                req.append(R(src, "死亡", a))
                if m != "LL":
                    deaths = (a,)
                    b = replace(b, dead=frozenset({a}))
            if m != "FS":
                req.append(R(src, "主人公死亡"))
                demands.add("主人公死亡")
        f = self.batch((code, start), req, (("事件完成", (a,), code),), rec)
        self.emit("效果", f)
        child = completion = None
        if m == "WM":
            child = self.fail_trigger(a, b, demands)
        if m == "MC":
            completion = (
                self.batch(
                    ("触发", len(self.s.log) + 2), (R((a, "愚者"), "减", (a, "不安"), 2),), board=b
                ),
                dict(b=replace(b, n=Frozen({("医院", "密"): 2}))),
            )
            completion = (
                replace(completion[0], frozen=(self.s.p, b, len(self.s.log) + 2)),
                completion[1],
            )
        self.settle(b=b, dead=deaths, demands=demands, child=child, completion_child=completion)
        self.emit("现象", msg=(Message(P, "无现象", w),) if m == "AHR" else ())
        self.end_step()

    def fail_trigger(self, a, b, demands):
        return (
            self.batch(("触发", len(self.s.log)), (R((a, "关键人物"), "失败"),), board=b),
            dict(demands=demands | {"失败"}),
        )

    def last_day(self):
        self.emit("事件尾", self.batch(("事件尾",)), "步骤尾", "进入交替")
        self.settle()
        self.end_step()
        self.emit("进入交替", "交替", phase=8)
        self.emit("交替", "日末前置", p=replace(self.s.p, phase=9, leader=self.s.p.leader + 1))
        b = self.s.b
        if self.m == "HSA":
            selected = ((1, "职员"),)
            req = (R(("地缚", 1), "EX", 1, "职员"), R(("附身", 2), "死亡", "班长"))
            f = self.batch(("HSA", 9), req, remaining=(Frame("取下", args=((2, "班长"),)),))
            self.emit(
                "日末前置",
                f,
                "步骤尾",
                "阶段强制",
                who={J},
                domain=(selected,),
                value=selected,
                secret=True,
            )
            b = replace(b, ex=Frozen({1: "职员", 2: "班长"}), dead=frozenset({"班长"}))
            self.settle(b=b, dead=("班长",), child=self.fail_trigger("班长", b, set()), cut=True)
            self.end_step()
            return
        if self.m == "AHR":
            f = self.batch(("AHR", 9), (R(("AHR", 9), "槽", value=1),))
            self.emit("日末前置", f, "阶段强制")
            self.settle(b=replace(b, x=1))
        else:
            self.emit("日末前置", "阶段强制")
        self.skills(9)
        self.emit("日末出口", "轮末", phase="轮末", demands={"最终日完"})

    def close(self, first):
        s = self.s
        m = self.m
        l = s.p.loop
        msg = rec = ()
        reasons = {
            "FS": ("医生", "亲友"),
            "BTX": "BTX.R2",
            "BTX+": "BTX+.R2",
            "AHR": ("女学生", "爱丽丝"),
        }
        if l == 1:
            reasons["MC"] = "MC.R5"
        if m == "FS":
            msg = (Message(P, "揭示", ("医生", "亲友")),)
            rec = (("揭示", "医生", "亲友"),)
        demands = s.q.demands
        if m in reasons:
            why = frozenset({reasons[m]})
            msg += (private(J, "轮末失败依据", why),)
            rec += (("轮末失败", why),)
            demands |= {"失败"}
        self.emit("轮末", "轮末取舍", demands=demands, msg=msg, rec=rec)
        self.emit("轮末取舍", "快照")
        snap = Snapshot(s.p, s.b, first, len(self.s.log), ())
        self.emit("快照", "分流", h=replace(s.h, prev=snap))
        if l < s.c.pub["loops"]:
            self.emit("分流", "商议", p=replace(s.p, loop=l + 1, phase="商议"))
        elif self.d == 0:
            self.emit("分流", phase="终局", winner={J})
        else:
            pc = "C推理" if m == "LL" else "决战准备"
            self.emit(
                "分流",
                pc,
                phase=pc,
                h=replace(self.s.h, eligible=frozenset({0, 1}) if m == "LL" else H),
            )

    def answers(self):
        if self.m == "LL":
            value = Frozen({1: "医生" if self.alt else "男学生"})
            domain = tuple(Frozen({1: a}) for a in self.s.c.roster)
            msg = (Message(P, "C推理", (2, value)), Message(P, "整组判定", self.alt))
            self.emit(
                "C推理",
                *(() if self.alt else ("决战准备",)),
                phase="终局" if self.alt else "决战准备",
                who={2},
                winner={2} if self.alt else None,
                value=value,
                domain=domain,
                msg=msg,
            )
            if self.alt:
                return
        s = self.s
        ex = Frozen({1: "库存", 2: "库存"}) if self.m == "HSA" else s.b.ex
        b = replace(self.initial.b, ex=ex, loc=s.b.origin, zone=s.b.zone)
        players = s.h.eligible
        self.emit("决战准备", "答题", phase="答题", b=b, msg=(Message(P, "资格", players),))
        answers = []
        for val in ANSWERS[self.m].split():
            roles = val[1:].split("/")
            for side, name in zip(("单",) if len(roles) == 1 else ("表", "里"), roles, strict=True):
                answers.append(((NAMES[val[0]], side), name))
        for j, answer in enumerate(answers):
            domain = tuple(product((k for k, v in answers[j:]), self.names["I"] + ("平民",)))
            if self.alt:
                answer = (("医生", "单"), "平民")
            self.emit(
                "答题",
                Frame("判题", args=answer),
                who=players,
                value=answer,
                domain=domain,
                msg=(Message(P, "作答", answer),),
            )
            h = self.s.h
            if not self.alt:
                h = replace(h, answered=h.answered | {answer[0]})
            done = self.alt or j == len(answers) - 1
            self.emit(
                "判题",
                *(() if done else ("答题",)),
                phase="终局" if done else "答题",
                h=h,
                winner=({J} if self.alt else players) if done else None,
                msg=(Message(P, "判定", not self.alt),),
            )
            if done:
                break

    def expand(self):
        self.emit("选队长", "轮前", p=Position(1, 0, "开局", 0), who=H, value=0, domain=(0, 1, 2))
        self.emit("轮前", "字母" if self.m == "LL" else "商议", phase="商议")
        for i in range(self.s.c.pub["loops"]):
            first = len(self.s.log) if i else 0
            self.opening()
            self.actions()
            self.skills(5)
            self.skills(6)
            self.event()
            if self.m in ("FS", "HSA", "AHR"):
                self.last_day()
            self.close(first)
        if self.d != 0:
            self.answers()
        return self
