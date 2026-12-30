"""离线反查。预测只取本人观察，不导出任何票或任务。"""
import json
import sys
from collections import Counter
from contextlib import closing
from copy import deepcopy
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[3]))
from decision.audit import replay
from decision.audit.later_guard.check import paths
from decision.visibility.verified import VerifiedHost
from preview.native import Engine

H = list("012")
Z = ("医院", "神社", "都市", "学校")


def area(z):
    return {"pick": {"group": ["J"], "arg": {"area": {"z": z}}}}


def predict(view):
    r, day, phase, leader, reports = 1, 0, "开局", False, []
    for kind, args in view["messages"]:
        if kind == "初区":
            assert len(args) == 1 and args[0] in Z
            reports.append(args[0])
        if kind != "盘面":
            continue
        start = 0
        for i, token in enumerate(args):
            if token != ";":
                continue
            match args[start:i]:
                case ["轮", "=", value]:
                    assert value == str(r + 1)
                    r = int(value)
                case ["日", "=", value]:
                    day = int(value)
                case ["阶段", "=", value]:
                    phase = value
                case ["队长", "=", value]:
                    assert value in H
                    leader = True
            start = i + 1
        assert start == len(args)
    roster = view["initial"]["secret"]["roster"]
    hand = any(card["name"] == "手下" for card in roster)
    ready = leader and phase == "开局" if r == 1 else phase == "商议"
    return hand and len(reports) == r - 1 and ready, r, day, phase, reports


def samples():
    for i in range(0, 17, 2):
        a = replay.cases[i]
        c, moves = a["config"], a["inputs"]
        assert all(x["name"] != "手下" for x in c["roster"])
        yield "原", c, moves
        v = deepcopy(c)
        v["roster"].append(dict(name="手下", origin=None, sources=[],
                                role=dict(front="平民", back=None)))
        v["title"] = "轮 = 2 ; 初区"
        v["extra"].setdefault("copy", None)
        if i != 16:
            v.update(talk=(i//2)%2, d=1)
        yield "新", v, [moves[0], area(Z[(i//2)%4])]
    for name, c, moves in paths():
        if name.startswith("基础") or name.endswith("私选") or name in ("BTX1","庚","辛","壬"):
            yield "扩", c, moves


def trace(c, moves, stats, classes, collisions):
    with closing(VerifiedHost(c)) as host:
        call = host._engine.call
        h = host._frames[0].handle
        run = call("expand", id=h, labels=moves)
        labels = run["labels"]
        assert [x for x in labels if x != "auto"] == moves
        now = call("state", id=h)["now"]
        before = None
        for i, label in enumerate(labels + [None]):
            if label != "auto":
                j = call("observe", id=h, seat="J")
                yes, r, day, phase, reports = predict(j)
                key = json.dumps(j, sort_keys=True, ensure_ascii=False)
                menu = call("domain", id=h)
                assert menu["mode"] != "自动"
                assert (r, day, phase) == (now["loop"], now["day"], now["phase"])
                actual = now["pc"] == "手下初区"
                assert classes.setdefault(key, actual) == actual == yes
                stats["正" if yes else "负"] += 1
                stats[menu["mode"]] += 1
                if yes:
                    assert menu == dict(mode="选", group=["J"], discussion=H if c["talk"] else [],
                                        labels=[area(z) for z in Z])
                    stats[("首" if r == 1 else "续")+str(c["talk"])] += 1
                    stats["入窗日"+str(day)] += 1
                    if r == 1:
                        assert inner == j
                        stats["内外同观"] += 1
                    elif c.get("d") == 1:
                        before = (i, [call("observe", id=h, seat=s) for s in H], reports)
                elif before:
                    index, views, old = before
                    assert i == index+1 and menu["group"] == H and now["pc"] == "商议"
                    assert views == [call("observe", id=h, seat=s) for s in H]
                    assert reports[:-1] == old and len(reports) == r
                    collisions.add(json.dumps(views, sort_keys=True))
                    stats["相邻对"] += 1
                    stats["同区对"] += reports[-1] == reports[-2]
                    before = None
                if label is None:
                    assert call("observe", id=run["result"]["id"], seat="J") == j
                    break
            if i == 1 and label == "auto":
                inner = call("observe", id=h, seat="J")
                assert now["pc"] == "轮前"
            step = call("step", id=h, label=label)
            h, edge = step["id"], step["entry"]
            msgs = [m for m in edge["messages"] if m["kind"] == "初区"]
            if now["pc"] == "手下初区":
                z = label["pick"]["arg"]["area"]["z"]
                assert msgs == [dict(kind="初区", args=[z], audience=["J"])]
                if now["loop"] > 1:
                    assert edge["messages"] == msgs
            else:
                assert not msgs
            stats["主死"] += sum(m["kind"] == "主人公死亡" for m in edge["messages"])
            now = edge["after"]
            stats["边"] += 1
        assert before is None


def main():
    if not __debug__:
        raise RuntimeError("须开启断言")
    classes, collisions = {}, set()
    counts = {k: Counter() for k in "原新扩"}
    for kind, c, moves in samples():
        stats = counts[kind]
        stats["路"] += 1
        trace(c, moves, stats, classes, collisions)
    for k, v in counts.items():
        print(k, dict(v))
    print("J初见及实收类", len(classes), "碰撞三席列类", len(collisions))


if __name__ == "__main__":
    main()
