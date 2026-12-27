"""正式后续历史样例。单独运行时只用 Rules.Driver 的 forward 核验。

选择和自动步数来自 initialize / domain / expand。cases() 本身不启动子进程，
不消费任何求解结果。每项 cut 是从根重放的成功边数，不是消息数。
"""

import json
import subprocess
from copy import deepcopy
from pathlib import Path


LEAN = Path(__file__).resolve().parents[2]


def _choice(actor, name, *args):
    return {"pick": {"group": [actor], "arg": {"choice": {"name": name, "args": list(args)}}}}


def _ability(*args):
    return _choice("J", "能力", *args)


def _play(actor, *pairs):
    play = {"cards": [[card, 1] for card, _ in pairs], "targets": [z for _, z in pairs]}
    return {"pick": {"group": [actor], "arg": {"play": play}}}


def _auto(n):
    return ["auto"] * n


def _start(draw=None):
    leader = {"pick": {"group": ["0", "1", "2"], "arg": {"leader": {"i": 0}}}}
    extra = [{"draw": {"order": draw}}] if draw else []
    return [leader, "auto", *extra, *_auto(6), _choice("J", "结束"), *_auto(3)]


def _to_power(first=("密谋+1", "学校"), h0=("友好+1", "医院"), h1=("友好+1", "神社"),
              *, cult=None, captain=0, last="都市"):
    """从 J 放牌到五任意。WM 的女学生等有禁密菜单，保留其放弃标签。"""
    j = _play("J", first, ("横向移动", "神社"), ("禁止不安", last))
    heroes = [_play("0", h0), _play("1", h1), _play("2", ("友好+1", "都市"))]
    response = _choice("J", "禁密", cult, "放弃", ";") if cult else "auto"
    return [j, *heroes[captain:], *heroes[:captain], *_auto(4), response, *_auto(11)]


def _person(name, role, origin):
    return dict(name=name, role=dict(front=role, back=None), origin=origin, sources=[])


def _delta(z, kind="密", value="1"):
    return ["盘面", ["实物", z, kind, "=", value, ";"]]


def _case(name, config, labels, budget, expected):
    case = dict(name=name, config=config, labels=labels, cut=len(labels) - budget)
    return deepcopy(case), expected


def _power(name, config, prefix, args, value="1"):
    return _case(name, config, [*prefix, _ability(*args), "auto"], 2, _delta(args[3], args[1], value))


def _fixtures():
    configs = json.loads((LEAN / "tests/configs.json").read_text(encoding="utf-8"))
    by_module = {c["m"]: c for c in configs}
    for c in configs:
        if "d" in c:
            c["d"] = 0
    master = ("职员", "密", "都市", "都市")
    moves = {
        "FS": master,
        "BTX": ("BTX.R11", "密", "", "都市"),
        "BTX+": ("BTX+.R11", "密", "", "都市"),
        "MZ": ("MZ.R6", "密", "", "都市"),
        "MC": master,
        "HSA": ("男学生", "不安", "学校", "班长"),
        "WM": ("刑警", "密", "都市", "都市"),
        "AHR": ("男学生", "不安", "学校", "女学生"),
        "LL": ("男学生", "密", "学校", "学校"),
    }
    for m, args in moves.items():
        c = by_module[m]
        path = _start("ABC" if m == "LL" else None) + _to_power(cult="女学生" if m == "WM" else None)
        yield _case(m + "-card", c, path[:-9], 1, _delta("学校"))
        yield _power(m + "-power", c, path, args, "2" if m == "LL" else "1")

    fs = by_module["FS"]
    standard = _start() + _to_power()
    phase_five = ["阶段", "=", "5", ";"]
    yield _case("FS-entry", fs, standard[:-4], 5, phase_five)

    # 同配置同一公告，分别消耗主谋与流言。后一条神社公告须把流言留到第二次。
    rumor = ("FS.R6", "密", "", "都市")
    r6 = deepcopy(dict(fs, x=["FS.R6"], extra={}))
    r6["roster"][0]["role"]["front"] = "平民"
    yield _power("FS-master", r6, standard, master)
    yield _power("FS-rumor", r6, standard, rumor)
    after_master = [*standard, _ability(*master), *_auto(4)]
    yield _power("FS-follow", r6, after_master, ("FS.R6", "密", "", "神社"))

    # 都市密已满，启用流言到下一菜单都静默。最后一边结束，才公告进入阶段六。
    capped = _start() + _to_power(("密谋+2", "都市"), last="学校")
    capped += [_ability(*master), *_auto(4), _ability(*rumor), *_auto(4), _choice("J", "结束")]
    yield _case("FS-silent", r6, capped, 5, ["盘面", ["阶段", "=", "6", ";"]])

    r4 = dict(fs, y="FS.R2", x=["FS.R4"], extra={}, roster=[
        _person("医生", "邪教徒", "医院"), _person("男学生", "关键人物", "学校"),
        _person("女学生", "传谣人", "学校"), _person("职员", "杀人狂", "都市"),
        _person("局外人", "主谋", "学校"),
    ])
    yield _power("FS-outsider", r4, _start() + _to_power(cult="医生"),
                 ("局外人", "密", "学校", "学校"), "2")
    territory = deepcopy(dict(fs, extra={"b": 0, "territory": "医院"}))
    territory["roster"][1]["name"] = "大人物"
    yield _power("FS-territory", territory, standard, ("大人物", "密", "医院", "医院"))

    # 对应规则疑点台账 U1。UP主远方，男学生附 EX，第 2 天禁密放在学校。
    end = _choice("J", "结束")
    to_event = [end, *_auto(4), _choice("0", "结束")]
    for role, other in (("主谋", "平民"), ("邪教徒", "关键人物")):
        cult = "UP主" if role == "邪教徒" else None
        c = dict(r4, loops=1, days=2, y="FS.R2" if cult else "FS.R1",
                 calendar=[dict(day=1, title="医院事故", note="", event="FS.E2", actor="黑猫", secret="")],
                 roster=[_person("UP主", role, "远方"), _person("男学生", other, "学校"),
                         *r4["roster"][2:4], _person("黑猫", "平民", "神社")])
        path = _start() + _to_power(("禁止友好", "医院"), cult=cult)
        path += [*to_event, *_auto(14), _choice("J", "强制", "J", "男学生", ";"), *_auto(4), end, *_auto(4)]
        path += _to_power(h1=("禁止密谋", "学校"), cult=cult, captain=1)
        if cult:
            yield _case("FS-U1", c, path[:-4], 5, phase_five)
        else:
            yield _power("FS-virtual", c, path, ("UP主", "密", "学校", "学校"))

    # 医生收到两枚不安。FS 真实自杀，MZ 为伪造事件，MC 和 AHR 分别走各自事件体。
    anxiety = ("不安+1", "医生")
    actor = _start() + _to_power(anxiety, anxiety) + to_event
    next_loop = [*actor, *_auto(18), end, *_auto(9)]
    yield _case("FS-reveal", fs, next_loop[:-7], 2, ["揭示", ["医生", "亲友"]])
    yield _case("FS-friend", fs, next_loop, 2, _delta("医生", "友"))
    yield _case("MZ-fake", by_module["MZ"], actor + _auto(6), 5, ["无现象", ["自杀"]])
    yield _case("MC-fool", by_module["MC"], actor + _auto(6), 5, _delta("医生", "不安", "撤下"))
    yield _case("AHR-world", by_module["AHR"], actor + _auto(15), 2,
                ["盘面", ["世界", "=", "1", ";", "槽", "=", "1", ";"]])

    # 魔女初区达两密，次轮因果线取前轮女学生的有效友好。
    for m in ("BTX", "BTX+"):
        path = _start() + _to_power(("密谋+1", "医院"), ("友好+1", "女学生"))
        path += [_ability(m + ".R11", "密", "", "医院"), *_auto(4), *to_event, *_auto(12), end, *_auto(9)]
        yield _case(m + "-cause", by_module[m], path, 2, _delta("女学生", "不安", "2"))

    monster = deepcopy(dict(by_module["HSA"], y="HSA.R2", x=["HSA.R7", "HSA.R9"]))
    monster["roster"] = monster["roster"][:3]
    monster["roster"][1]["role"]["front"] = "狼人"
    yield _power("HSA-monster", monster, standard, ("HSA.R9", "密", "", "都市"))
    yield _power("WM-rumor", by_module["WM"], _start() + _to_power(cult="女学生"),
                 ("WM.R9", "密", "", "都市"))

    # 0 席同发 A，1、2 席所见不同。另一路走满两天，第三日医生获得怪杰的密能力。
    ll = by_module["LL"]
    yield _power("LL-draw", ll, _start("ACB") + _to_power(), moves["LL"], "2")
    path = _start("ABC") + _to_power()
    for day in (1, 2):
        path += [end, *_auto(4), _choice(str(day - 1), "结束"), *_auto(12), end, *_auto(4)]
        path += _to_power(captain=day)
    yield _power("LL-third", dict(ll, days=3), path, ("医生", "密", "医院", "医院"))


def cases() -> list[dict]:
    return [case for case, _ in _fixtures()]


def _check(proc):
    def request(op, **params):
        proc.stdin.write(json.dumps(dict(op=op, **params), ensure_ascii=False) + "\n")
        proc.stdin.flush()
        response = json.loads(proc.stdout.readline())
        if "error" in response:
            raise ValueError((name, response["error"]))
        return response["ok"]

    histories = {}
    for case, expected in _fixtures():
        name = case["name"]
        labels = case["labels"]
        n = len(labels)
        assert name not in histories and 0 <= case["cut"] < n <= case["cut"] + 5, name
        start = request("initialize", config=case["config"])["id"]
        final = request("replay", id=start, labels=labels)["id"]
        if name in {"FS-master", "FS-rumor"}:
            # 同一授权历史，下一决策原始域不同。神社是检验剩余流言次数的目标。
            menu = request("replay", id=final, labels=_auto(3))["id"]
            options = request("domain", id=menu)["labels"]
            assert (_ability("FS.R6", "密", "", "神社") in options) == (name == "FS-master")
            assert (_ability("职员", "密", "都市", "都市") in options) == (name == "FS-rumor")
        if name == "FS-U1":
            point = request("replay", id=start, labels=labels[:70])["id"]
            options = request("domain", id=point)["labels"]
            assert options == [_choice("J", "禁密", "UP主", "放弃", ";")]
        histories[name] = []
        for seat in ("0", "1", "2"):
            before = request("observe", id=final, seat=seat, length=n - 1)
            after = request("observe", id=final, seat=seat)
            histories[name].append(after)
            prior = before["messages"]
            new = after["messages"][len(prior):]
            assert prior == after["messages"][:len(prior)], (name, seat)
            if expected[0] == "阶段":  # 回收放置牌与阶段号合并在同一条盘面公告中
                assert len(new) == 1 and new[0][0] == "盘面" and new[0][1][-4:] == expected, (name, seat, new)
            else:
                assert expected in new, (name, seat, new)
            if name == "FS-friend":
                assert ["揭示", ["医生", "亲友"]] in prior
            if name == "FS-U1":
                assert _delta("学校") not in prior
            if name == "FS-silent":
                assert request("observe", id=final, seat=seat, length=37) == before
        print(f"{name} {case['cut']} -> {n}", flush=True)

    assert histories["FS-master"] == histories["FS-rumor"]
    assert histories["WM-power"] == histories["WM-rumor"]
    assert histories["LL-power"][0] == histories["LL-draw"][0]
    for i in (1, 2):
        assert histories["LL-power"][i] != histories["LL-draw"][i]
    print(f"{len(histories)} cases verified")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("回放核验须启用断言")
    with subprocess.Popen([LEAN / ".lake/build/bin/forward.exe"], stdin=subprocess.PIPE,
                          stdout=subprocess.PIPE, encoding="utf-8") as process:
        _check(process)
