"""从正式 forward 取得完整合法路径，独立列预期，再送入实际历史展开程序。

从 lean 目录运行 python -B -X utf8 audit/joint/rule_cases.py。旧 JSONL 仅作输入，
授权观察、状态和原始标签均由本次正向重算。局部代入在 rule_cases.lean 单独执行。
"""
import argparse
from copy import deepcopy
import json
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
LEAN = HERE.parents[1]
BIN = LEAN / ".lake/build/bin"
sys.path.insert(0, str(LEAN / "audit/algebra"))
from review_flow import script, day, card, pick, play
import review_flow
from choice_order import fixtures

SEATS = ["0", "1", "2"]
LEAD = pick(SEATS, "leader", i=0)


def choice(w, name, *args):
    return pick(w, "choice", name=name, args=list(args))


def end(w="J"):
    return choice(w, "结束")


def basic(i=0):
    return ([end()] if i == 0 else []) + [
        play("J", ["竖向移动", "禁止友好", "横向移动"], ["神社", "学校", "医院"]),
        *(play(str((i+d) % 3), ["友好+1"], [z]) for d, z in enumerate(["医院", "神社", "学校"]))
    ]


BASE = [card("职员", "主谋", "都市"), card("男学生", "传谣人", "学校")]
FS = dict(script("FS", 1, [6], BASE), days=2)


def fixture(name, line):
    rows = (HERE / f"choice-{name}.jsonl").read_bytes().splitlines()
    return json.loads(rows[line-1])["config"], json.loads(rows[line])["labels"]


def ask(op, **kwargs):
    print(json.dumps(dict(op=op, **kwargs), ensure_ascii=False), file=forward.stdin, flush=True)
    result = json.loads(forward.stdout.readline())
    if "error" in result:
        raise ValueError(op, result["error"])
    return result["ok"]


def validate(config, failure=None):
    try:
        assert ask("validate", config=config) is True and failure is None, config
    except ValueError as err:
        assert err.args == ("validate", "冲突 " + str(failure)), (err, config)


class Trace:
    def __init__(self, name, config, steps, *, raw=False):
        self.name = name
        self.config = config
        root = ask("initialize", config=config)["id"]
        r = ask("replay" if raw else "expand", id=root, labels=steps)
        self.id = (r if raw else r["result"])["id"]
        self.log = ask("state", id=self.id)["log"]
        self.labels = [e["label"] for e in self.log]
        assert self.labels == (steps if raw else r["labels"])
        self.checks = []

    def state(self, n):
        return self.log[n-1]["after"]

    def view(self, n, seat="joint"):
        auth = dict(audience=seat, authorized=seat == "joint")
        return dict(ask("observeGrouped", id=self.id, length=n, **auth), **auth)

    def check(self, a, b, target=None, *, good=True, both=True, count=None):
        q = target if target is not None else self.view(b)
        self.checks.append(dict(start=a, finish=b, query=q, present=good, both=both, count=count))

    def job(self):
        assert self.checks, self.name
        return dict(name=self.name, config=self.config, labels=self.labels, checks=self.checks)


def casting():
    t = Trace("01-部分适用", FS, [
        LEAD, end(), play("J", ["斜向移动", "禁止友好", "密谋+2"], ["神社", "学校", "医院"]),
        *basic()[2:]])
    for n, expected in [(12, ["手中"]*3), (28, ["已用", "手中", "已用"])]:
        zones = {k: place for (owner, (k, _)), (place, _) in t.state(n)["zones"] if owner == "J"}
        assert [zones[k] for k in ("斜向移动", "禁止友好", "密谋+2")] == expected
    t.check(0, 5)
    t.check(12, 17, both=False)
    t.check(17, 28)
    yield t

    mobs = [card(n, "暴徒", z) for n, z in [("女学生", "学校"), ("护士", "医院"), ("巫女", "神社")]]
    for i in range(4):
        c = script("FS", 1, [5], [card("医生", "亲友", "医院"), *BASE, *mobs[:i]], b=i)
        validate(c, "附参" if i == 3 else None)
    mimic = card("模仿犯", None, "都市")
    validate(dict(FS, roster=[*BASE, mimic], extra={"copy": "职员"}))
    validate(script("BTX", 1, [6, 11], [card("女学生", "关键人物", "学校"),
             card("职员", "传谣人", "都市"), mimic], copy="女学生"), "角色约束")
    mc = [card("医生", "愚者", "医院"), card("男学生", "传谣人", "学校"),
          card("职员", "偏执狂", "都市"), card("女学生", "双胞胎", "学校"), card("护士", "亲友", "医院")]
    days = [dict(day("MC", 9, "自杀", a), day=i+1) for i, a in enumerate(["医生", "女学生", "模仿犯"])]
    validate(dict(script("MC", 1, [6, 7], mc, days[:2]), days=2))
    for n in [2, 3]:
        validate(dict(script("MC", 1, [6, 7], [*mc, mimic], days[:n], copy="医生"), days=n),
                 "角色约束" if n == 2 else None)
    print("04/05 FS 暴徒 0–3，固定复制及 BTX 限定，MC 截顶与两日、三日通过", flush=True)
    for who in ["医生", "AI"]:
        rows = [card("女学生", "关键人物", "学校"), card("职员", "传谣人", "都市"),
                card(who, "平民", "医院" if who == "医生" else "都市")]
        validate(script("BTX+", 1, [6, 11], rows, t=who), "角色约束" if who == "AI" else None)
    inputs = [*review_flow.casting(), *review_flow.constraints()]
    for name, c, legal in inputs:
        try:
            assert ask("validate", config=c) is True and legal, name
        except ValueError as err:
            assert not legal and err.args[1].startswith("冲突 "), (name, err)
    print(f"BTX+ 转换不能修复 AI 平民及 {len(inputs)} 组额外制作对照通过", flush=True)


def appearance():
    # 沿用正向交叉复验的制作和选择，取本次日志定位三种不同登场时点。
    cards = [card("临时工", "主谋", "都市"), card("男学生", "传谣人", "学校"), card("黑猫", "平民", "神社"),
             card("学者", "平民", "医院"), card("神灵", "平民", "神社"), card("转校生", "平民", "学校"),
             card("手下", "平民", None)]
    c = dict(script("FS", 1, [6], cards, day=1, loop=2), talk=1, loops=2, days=2)
    steps = [LEAD, pick("J", "area", z="神社"), choice("J", "轮初强制", "友"), end(),
             play("J", ["不安+1", "密谋+2", "横向移动"], ["临时工", "都市", "神社"]),
             play("0", ["友好+2"], ["临时工"]), play("1", ["友好+1"], ["学校"]), play("2", ["友好+1"], ["都市"]),
             end(), end("0"), end(), play("J", ["不安+1", "密谋+1", "横向移动"], ["医院", "学校", "神社"]),
             play("1", ["友好+1"], ["医院"]), play("2", ["友好+1"], ["学校"]), play("0", ["友好+1"], ["都市"]),
             end(), end("1"), end(), pick("J", "area", z="学校")]
    t = Trace("FS-候场", c, steps)
    expected = [("转校生", 1, 1), ("临时工？", 1, 2), ("神灵", 2, 1)]
    for who, loop, day_no in expected:
        n = next(i for i in range(1, len(t.log)+1) if who in dict(t.state(i)["loc"]))
        assert (t.state(n)["loop"], t.state(n)["day"]) == (loop, day_no)
        t.check(n-1, n)
    yield t


def doctor():
    c = script("FS", 1, [6], [*BASE, card("医生", "平民", "医院"), card("住院患者", "平民", "医院")],
               [day("FS", 5, "自杀", "住院患者")])
    ts = []
    for actor, amt in [("住院患者", "1"), ("男学生", "1"), ("住院患者", "-1")]:
        steps = [LEAD, end(), play("J", ["竖向移动", "不安+1", "横向移动"], ["都市", "住院患者", "神社"]),
                 play("0", ["友好+2"], ["医生"]), play("1", ["友好+1"], ["神社"]),
                 play("2", ["友好+1"], ["都市"]), end(),
                 choice("0", "友好", "医生", "1", "医院", "", "住院患者", amt), end("0")]
        t = Trace(f"08/09-FS-{actor}-{amt}", dict(c, calendar=[dict(c["calendar"][0], actor=actor)]), steps)
        assert [["住院患者", "不安"], 1] in t.state(38)["tokens"]
        assert len(t.state(39)["friendUses"]) == 1
        marks = t.state(41)["tokens"]
        assert [["医生", "友"], 2] in marks
        assert [v for (a, _), v in marks if a == "住院患者"] == ([2] if amt == "1" else [])
        passed = actor == "住院患者" and amt == "1"
        assert t.state(46)["occurred"] == ([1] if passed else [])
        assert t.state(48)["dead"] == (["住院患者"] if passed else [])
        t.check(37, 41)
        t.check(45, 48)
        ts.append(t)
    good, other, less = ts
    assert good.view(45) == other.view(45) and good.view(46) != other.view(46)
    other.check(45, 46, good.view(46), good=False)
    assert good.view(41) != less.view(41)
    yield from ts


def reuse():
    primary = choice("J", "能力", "职员", "密", "都市", "都市")
    rule = choice("J", "能力", "FS.R6", "密", "", "都市")
    shrine = choice("J", "能力", "FS.R6", "密", "", "神社")

    def first(w):
        return [LEAD, *basic(), w, end(), end("0"), end()]

    p = Trace("11/16-FS-I1", FS, [*first(primary), *basic(1), shrine])
    q = Trace("11/16-FS-R6", FS, [*first(rule), *basic(1), primary])
    assert p.view(32) == q.view(32) == p.view(33) == q.view(33)
    assert p.view(38) == q.view(38) and p.state(38)["completed"] != q.state(38)["completed"]
    assert p.view(80) == q.view(80) and p.view(82) != q.view(82)
    for t in [p, q]:
        t.check(32, 33, count=8)
        t.check(32, 38, count=2)
        t.check(80, 82, count=1)
    q.check(80, 82, p.view(82), good=False)
    yield p
    yield q

    moved = Trace("12-FS-移位", FS, [*first(rule),
        play("J", ["斜向移动", "竖向移动", "禁止友好"], ["职员", "神社", "学校"]),
        *basic(1)[1:], choice("J", "能力", "职员", "密", "神社", "神社")])
    assert ["职员", "神社"] in moved.state(80)["loc"] and moved.view(80) != p.view(80)
    assert moved.state(82)["tokens"] == p.state(82)["tokens"]
    moved.check(80, 82)
    yield moved

    loop = Trace("15-FS-复原", dict(FS, loops=2), [*first(rule), *basic(1), primary,
                 end(), end("1"), end(), end(), *basic(2), shrine])
    assert [["都市", "密"], 2] in loop.state(82)["tokens"]
    assert "失败" in loop.state(106)["demands"] and loop.state(109)["loop"] == 2
    assert len(loop.state(110)["completed"]) == 2 and loop.state(111)["completed"] == []
    assert loop.state(144)["completed"] == [["J", "FS.R6", "密"]]
    loop.check(105, 111)
    loop.check(139, 144)
    yield loop


def movement():
    c, ls = fixture("visibility", 63)
    # 将第二张竖移改为横移。两张现场主人的终点同为学校，仍要选人。
    ls[57]["pick"]["arg"]["play"]["cards"][0][0] = "横向移动"
    for name, c, ls, n in [("MZ", c, ls, 61), ("HSA", *fixture("outside-observations", 53), 40)]:
        options = [choice(SEATS, "跟随", who) for who in ["大人物", "大小姐"]]
        ts = [Trace("10-"+name+"-"+label["pick"]["arg"]["choice"]["args"][0],
                    c, [*ls[:n], label], raw=True) for label in options]
        a, b = ts
        assert a.view(n) == b.view(n) and a.view(n+1) != b.view(n+1)
        for t, target in zip(ts, ["大人物", "大小姐"]):
            old = dict(t.state(n)["loc"])
            frozen = dict(t.state(n)["settledLoc"])
            final = dict(t.state(n+1)["loc"])
            for k in ["大人物", "大小姐"]:
                assert old[k] != frozen[k] == final[k]
            assert final["从者"] == frozen[target]
            assert (frozen["大人物"] == frozen["大小姐"]) == (name == "MZ")
            t.check(n, n, count=1)
            t.check(n, n+1, count=1)
            yield t


def zero():
    event, n, variants = next(fixtures())
    assert (event, n) == ("MZ.E7", 133)
    a, b = [Trace(f"07-MZ-{k}", c, ls[:n+1], raw=True)
            for k, (c, ls) in enumerate(variants[::2], 1)]
    assert a.view(n) == b.view(n)
    assert a.view(n+1, "0") == b.view(n+1, "0") == a.view(n, "0")
    for i, t in enumerate([a, b], 1):
        assert t.view(n+1)["choiceGroups"][-1] == [0, 0, i]
        t.check(n, n+1)
        t.check(n, n+1, a.view(n+1, "0"))
    b.check(n, n+1, a.view(n+1), good=False)
    yield a
    yield b


def events():
    c, _ = fixture("outside-observations", 1)
    ts = []
    for k in ["MZ.E3", "MZ.E7"]:
        event = dict(c["calendar"][0], actor="黑猫", event=k)
        t = Trace("02/14-"+k, dict(c, calendar=[event]), [LEAD, end(),
                  play("J", ["竖向移动", "禁止友好", "密谋+2"], ["医院", "学校", "神社"]),
                  *basic()[2:], end(), end("0")])
        assert t.state(39)["occurred"] == [1] and t.state(44)["dead"] == []
        assert ["无现象", ["破局"]] in t.view(44)["views"][0]["messages"]
        t.check(38, 44)
        ts.append(t)
    assert ts[0].view(44) == ts[1].view(44)
    yield from ts

    people = [card("黑猫", "主谋", "神社"), card("小女孩", "亲友", "学校"),
              card("职员", "杀人狂", "都市", source="MC.R9"), card("医生", "杀人狂", "医院", source="MC.R10")]
    ts = []
    for i, actor in enumerate(["小女孩", "黑猫"]):
        c = script("MC", 5, [9, 10], people, [day("MC", 11, "银色子弹", actor)])
        t = Trace("17-MC-"+actor, c, [LEAD, *basic()[:2], play("0", ["不安+1"], ["小女孩"]),
                  *basic()[-2:], end(), end("0")])
        assert t.state(39)["occurred"] == [1] and t.state(39)["meter"] == i
        assert ["无现象", ["银色子弹"]] in t.view(44)["views"][0]["messages"]
        t.check(38, 39)
        ts.append(t)
    a, b = ts
    assert a.view(38) == b.view(38)
    h = a.view(39)
    for prev, mid, nxt in zip(b.view(38)["views"], h["views"], b.view(39)["views"]):
        assert prev["messages"] + [["事件", ["银色子弹", "发生"]]] == mid["messages"]
        assert mid["messages"] + [["盘面", ["槽", "=", "1", ";"]]] == nxt["messages"]
    b.check(38, 39, h, good=False)
    b.check(38, 50)
    yield a
    yield b


def declarations():
    c, ls = fixture("outside-observations", 81)
    t = Trace("13-WM-重试", c, ls[:44], raw=True)
    assert t.labels[37] == t.labels[40]
    for i, n in enumerate([39, 42], 1):
        s = t.state(n)
        assert s["meter"] == i and not s["friendUses"] and s["friendRejected"][0] == n-1
        t.check(n-2, n)
    yield t

    c, ls = fixture("outside-five", 29)
    # 当前程序 J 方向发动 AI，事件参数归 J。旧录制中这一标签不能直接重放。
    ls[39] = choice("J", "事件参数", "J", "医生", ";")
    t = Trace("AHR-童谣", c, ls[:48], raw=True)
    assert t.state(34)["friendUses"] == [[[1, [1, "5"]], ["J", ["AI", 1]]]]
    assert t.view(39) == t.view(40)
    assert t.state(47)["dead"] == ["医生"] and not t.state(47)["occurred"]
    t.check(39, 40)
    t.check(40, 47)
    yield t
    t = Trace("AHR-次元转换", review_flow.ahr(False, "医生"), review_flow.hand("医生"))
    assert t.state(41)["world"] and t.state(41)["meter"] == 0
    assert ["无现象", ["次元转换"]] in t.view(44)["views"][0]["messages"]
    assert t.state(53)["meter"] == 1
    t.check(38, 53)
    yield t


def llcfg(copy=False):
    cards = [card("学者", "关键人物", "医院"), card("职员", "杀手", "都市"),
             card("刑警", "主谋", "都市"), card("偶像", "网络名流", "都市"),
             card("军人", "密钥", "医院"), card("黑猫", "怪杰", "神社"),
             card("大小姐", "传谣人", "学校"), card("男学生", "平民", "学校"),
             card("女学生", "平民", "学校"), card("小女孩", "平民", "学校"),
             card("教师", "平民", "学校"), card("医生", "平民", "医院")]
    days = [dict(day("LL", 3, "医院事故", "黑猫"), day=4)]
    if copy:
        cards.append(card("模仿犯", None, "都市"))
        days.insert(0, dict(day("LL", 5, "希望之光", "男学生"), day=2))
    return dict(script("LL", 5, [11, 12], cards, days, **({"copy": "学者"} if copy else {})), days=4)


def letters():
    options = ask("page", id=ask("expand", id=ask("initialize", config=llcfg())["id"],
                                 labels=[LEAD])["result"]["id"], offset=0, size=7)
    assert [k["draw"]["order"] for k in options] == ["ABC", "ACB", "BAC", "BCA", "CAB", "CBA"]
    a, b = [Trace("06-LL-"+s, llcfg(), [LEAD, {"draw": {"order": s}}]) for s in ("ABC", "ACB")]
    one = a.view(5, "0")
    assert one == b.view(5, "0") and a.view(5) != b.view(5)
    for t in [a, b]:
        t.check(2, 5, one, count=2)
        t.check(2, 5, count=1)
    impossible = deepcopy(a.view(5))
    msg = impossible["views"][1]["messages"][2]
    assert msg == ["字母", ["B"]]
    msg[1][0] = "A"
    a.check(2, 5, impossible, good=False)
    yield a
    yield b


def locks():
    def place(leader, *pairs):
        order = [(i+leader) % 3 for i in range(3)]
        return [basic()[1], *(play(str(i), [pairs[i][0]], [pairs[i][1]]) for i in order)]

    def use(i, a, z, *args):
        return choice(str(i), "友好", a, "1", z, "", *args)

    start = [LEAD, {"draw": {"order": "ABC"}}, choice("J", "轮初强制", "友"), end(),
             *place(0, ("友好+2", "男学生"), ("友好+2", "女学生"), ("友好+1", "小女孩")), end(),
             use(0, "男学生", "学校", "女学生"), use(0, "女学生", "学校", "男学生"),
             use(0, "小女孩", "学校"), end("0"), end(),
             *place(1, ("友好+1", "医生"), ("友好+1", "学者"), ("友好+2", "教师")), end(), end("1")]
    for name, hope, copy in [("登记锁", False, False), ("提交后锁", True, False), ("余希", True, True)]:
        event = [choice("1", "事件参数", "1", "模仿犯", ";")] if copy else []
        steps = [*start, *event, end(), *place(2, ("友好+1", "教师"), ("友好+1", "医生"),
                 ("希望+1" if hope else "友好+1", "学者")), end(), use(2, "教师", "学校", "男学生", "-1"),
                 use(2, "医生", "医院", "学者", "-1"), use(2, "学者", "医院")]
        t = Trace("LL-"+name, llcfg(copy), steps)
        n = 167 if copy else 161
        assert len(t.state(n-1)["沟通"]) == 5 and len(t.state(n)["沟通"]) == 6
        assert len(t.state(n)["friendUses"]) == 6
        marks = t.state(n)["tokens"]
        assert [["教师", "友"], 3] in marks
        assert [["学者", "友"], 2 if hope else 3] in marks
        assert ([["学者", "希"], 1] in marks) == hope
        assert t.state(n)["winners"] == ([] if hope else ["1"])
        last = n + (5 if hope else 1)
        assert len(t.labels) == last and t.state(last)["winners"] == ([] if copy else ["1"])
        if hope:
            assert not any(a == "学者" for (a, _), v in t.state(n+2)["tokens"])
            assert ([["模仿犯", "希"], 1] in t.state(last)["tokens"]) == copy
            assert not t.state(last-1)["winners"]
        else:
            assert marks == t.state(last)["tokens"]
        t.check(n-2, last)
        yield t


def verify(groups):
    packages = []
    for group in groups:
        for t in group():
            packages.append(json.dumps(t.job(), ensure_ascii=False))
    subprocess.run([BIN / "ruleCases.exe"], encoding="utf8", check=True, input="\n".join(packages)+"\n")
    print(f"重放 {len(packages)} 条合法路径通过")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("验收须开启断言")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--forward", type=Path, default=BIN / "forward.exe", help="本次正向复算程序路径")
    args = parser.parse_args()
    groups = [casting, appearance, doctor, reuse, movement, zero, events, declarations, letters, locks]
    with subprocess.Popen([args.forward.resolve()], stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                          encoding="utf8") as forward:
        verify(groups)
