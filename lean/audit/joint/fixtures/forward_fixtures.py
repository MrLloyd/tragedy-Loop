"""只向封存的正式 forward 提交制作和原始标签。生成或逐项复核独立测试预期。"""
from __future__ import annotations

import argparse
import hashlib
import itertools
import json
from contextlib import contextmanager
from pathlib import Path
from subprocess import PIPE, Popen


HERE = Path(__file__).resolve().parent
LEAN = HERE.parents[2]
SEATS = ("0", "1", "2")
ROLES = ("主谋", "关键人物", "杀手", "传谣人")
SWAP = ("传谣人", "关键人物", "杀手", "主谋")
RUMOR = ("FS.R6", "密", "", "学校")
LADY = ("大小姐", "密", "学校", "学校")
LAND = ("大人物", "密", "学校", "学校")
KILL = ("护士", "杀害", "医院", "医生")


def config(roles, alternate=False):
    names = ("大小姐", "医生", "护士", "大人物" if alternate else "职员")
    areas = ("学校", "医院", "医院", "都市")
    roster = [
        dict(name=name, role=dict(front=role, back=None), origin=area, sources=[])
        for name, role, area in zip(names, roles, areas, strict=True)
    ]
    event = dict(day=1, title="失踪", note="", event="FS.E3", actor="大小姐", secret="")
    return dict(m="FS", seats=4, talk=0, special="", loops=2, days=2,
                calendar=[event], d=1, title="", y="FS.R3", x=["FS.R6"],
                roster=roster, extra={"territory": "学校"} if alternate else {})


@contextmanager
def forward(exe):
    with Popen([exe], stdin=PIPE, stdout=PIPE, encoding="utf8") as p:
        def send(op, *, rejection=None, **args):
            print(json.dumps(dict(op=op, **args), ensure_ascii=False), file=p.stdin, flush=True)
            reply = json.loads(p.stdout.readline())
            if rejection is not None:
                assert reply == {"error": f"{rejection} 非法标签"}, (op, reply)
                return
            assert set(reply) == {"ok"}, (op, reply)
            return reply["ok"]
        yield send


def observe(send, handle, **options):
    views = [send("observe", id=handle, seat=seat, **options) for seat in SEATS]
    assert all(v["initial"]["secret"] is None for v in views)
    return views


def play(menu, day, miss):
    seat = menu["group"][0]
    if seat == "J":
        if day == 1:
            plan = {"不安+1": "都市" if miss else "大小姐", "禁止友好": "医院", "密谋+2": "医生"}
        else:
            plan = {"不安+1": "神社", "禁止友好": "医院", "不安-1": "都市"}
    else:
        plan = {"友好+1": ("学校", "神社", "医院")[int(seat)]}
    cards = next(hand for hand in menu["hands"] if {c[0] for c in hand} == set(plan))
    targets = [plan[c[0]] for c in cards]
    assert targets in menu["positions"]
    return dict(pick=dict(group=[seat], arg=dict(play=dict(cards=cards, targets=targets))))


def trajectory(exe, case):
    """仅选择作者指定的路线，逐步询问正式域，遇到差异立即失败。"""
    c = config(SWAP if case in ("cross", "alternate") else ROLES, case == "alternate")
    last_loop = 2 if case == "cross" else 1
    actions = {(1, 1, "五任意"): LADY if case == "same" else RUMOR}
    if case == "cross":
        actions[1, 1, "九任意"] = KILL
    if case != "spent":
        actions[last_loop, 2, "五任意"] = {"alternate": LAND, "miss": LADY}.get(case, RUMOR)
    with forward(exe) as send:
        start = handle = send("initialize", config=c)["id"]
        labels, cuts, counts = [], [], [0, 0, 0]
        state = dict(loop=1, day=0, pc="开局")
        for _ in range(200):  # 测试守卫，未到指定截点则整例失败
            menu = send("domain", id=handle)
            at = (state["loop"], state["day"], state["pc"])
            if at == (last_loop, 2, "五任意"):
                assert ("学校" in dict(state["loc"]).values()) == (case == "miss")
                if case == "spent":
                    assert all(RUMOR != tuple(l["pick"]["arg"]["choice"]["args"])
                               for l in menu["labels"])
                    break
            if "hands" in menu:
                label = play(menu, state["day"], case == "miss")
            elif at in actions:
                use = actions.pop(at)
                label = dict(pick=dict(group=["J"], arg=dict(choice=dict(name="能力", args=list(use)))))
                assert label in menu["labels"]
            else:
                # 0 号首队长，未一致，失踪选医院，其余任意菜单选结束
                label = menu["labels"][0]
            result = send("step", id=handle, label=label)
            labels.append(label)
            handle, entry = result["id"], result["entry"]
            state = entry["after"]
            assert entry["label"] == label
            for m in entry["messages"]:
                for j, seat in enumerate(SEATS):
                    counts[j] += int(seat in m["audience"])
            cuts.append(dict(depth=len(labels), loop=state["loop"], day=state["day"],
                             point=state["pc"], counts=counts.copy()))
            if state["day"] == 2 and state["pc"] == "任意完成":
                break
        else:
            raise AssertionError("未到预定发布点")
        assert not actions
        assert len(labels) == dict(same=92, spent=90, cross=161, alternate=92, miss=82)[case]
        assert dict(state["loc"])["大小姐"] == ("学校" if case == "miss" else "医院")
        assert ([["医院", "密"], 1] in state["tokens"]) == (case != "miss")
        assert [["学校", "密"], 1 if case in ("cross", "spent") else 2] in state["tokens"]
        views = observe(send, handle)
        occurrence = "未发生" if case == "miss" else "发生"
        assert all(["事件", ["失踪", occurrence]] in view["messages"] for view in views)
        replay = send("replay", id=start, labels=labels)["id"]
        assert observe(send, replay) == views
        if case == "alternate":
            # 大人物主谋的阶段次数按日重置。调换来源或连用两个日次也合法。
            for final in (labels[32], labels[90]):
                other = labels.copy()
                other[32], other[90] = labels[90], final
                assert observe(send, send("replay", id=start, labels=other)["id"]) == views
        # 每个原始边界都用 observe(length) 独立核对，保留零消息边与多消息边。
        for cut in cuts:
            prefix = observe(send, replay, length=cut["depth"])
            assert prefix == slice_views(views, cut)
        return dict(config=c, labels=labels, views=views, cuts=cuts)


def slice_views(views, cut):
    return [dict(initial=v["initial"], messages=v["messages"][:n])
            for v, n in zip(views, cut["counts"], strict=True)]


def key(c):
    """仅在本封闭样本内可逆，固定模板以外只需记录丁是哪张卡和四人身份。"""
    return [c["roster"][-1]["name"], *(row["role"]["front"] for row in c["roster"])]


def opening(exe, same, alternate):
    targets = {name: slice_views(t["views"], t["cuts"][3])
               for name, t in (("same", same), ("alternate", alternate))}
    results = {name: {a: [] for a in (*SEATS, "joint")} for name in targets}
    widths = [0] * 5
    for alt in (False, True):
        with forward(exe) as send:
            for roles in itertools.permutations(ROLES):
                c = config(roles, alt)
                level = [send("initialize", config=c)["id"]]
                for depth in range(5):
                    widths[depth] += len(level)
                    children = []
                    for h in level:
                        actual = observe(send, h)
                        for name, expected in targets.items():
                            for seat, one, want in zip(SEATS, actual, expected, strict=True):
                                if one == want:
                                    results[name][seat].append(key(c))
                            if actual == expected:
                                results[name]["joint"].append(key(c))
                        if depth < 4:
                            for label in send("enabled", id=h)["labels"]:
                                children.append(send("step", id=h, label=label)["id"])
                    level = children
    assert widths == [48, 144, 144, 288, 288]
    for name, by_audience in results.items():
        expected = [key(config(r, name == "alternate")) for r in itertools.permutations(ROLES)]
        assert all(keys == expected for keys in by_audience.values())
    return dict(depth=4, widths=widths, keys=results)


def two_days(exe, same, spent):
    """对两个指定标签序列及其前缀逐一重放。独立于首盘全标签穷举。"""
    assert slice_views(same["views"], same["cuts"][89]) == spent["views"]
    repeated = spent["labels"] + same["labels"][90:]
    assert len(repeated) == 92 and same["labels"][32] != repeated[32]
    keys90, keys92 = [], []
    for roles in itertools.permutations(ROLES):
        with forward(exe) as send:
            c = config(roles)
            h = send("initialize", config=c)["id"]
            hit = send("replay", id=h, labels=spent["labels"])["id"]
            assert observe(send, hit) == spent["views"]
            keys90.append(key(c))
            send("replay", id=h, labels=repeated, rejection=90)
            if roles[0] == "主谋":
                hit = send("replay", id=h, labels=same["labels"])["id"]
                assert observe(send, hit) == same["views"]
                keys92.append(key(c))
            else:
                send("replay", id=h, labels=same["labels"], rejection=32)
    assert len(keys90) == 24 and len(keys92) == 6
    return dict(before=dict(depth=90, keys=keys90), after=dict(depth=92, keys=keys92))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="重新生成正式样本")
    parser.add_argument("--forward", type=Path, default=LEAN / ".lake/build/bin/forward.exe")
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("测试必须开启断言")
    exe = args.forward.resolve()
    with exe.open("rb") as f:
        digest = hashlib.file_digest(f, "sha256").hexdigest()
    release = json.loads((LEAN / "audit/algebra/release.json").read_text("utf8"))
    assert release["程序"]["forward"] == digest
    data = {}
    for name in ("same", "spent", "cross", "alternate", "miss"):
        t = data[name] = trajectory(exe, name)
        print(name, len(t["labels"]), t["cuts"][-1]["counts"], flush=True)
    data["closed"] = dict(forward=digest,
                          opening=opening(exe, data["same"], data["alternate"]),
                          twoDays=two_days(exe, data["same"], data["spent"]))
    for name, obj in data.items():
        path = HERE / (name + ".json")
        if args.write:
            path.write_text(json.dumps(obj, ensure_ascii=False, separators=(",", ":")) + "\n",
                            encoding="utf8", newline="\n")
        else:
            assert json.loads(path.read_text("utf8")) == obj, path
    print("正式正向复验通过，首盘 48 份制作共 912 个前缀，两日 24→6")


if __name__ == "__main__":
    main()
