"""可信端离线核对。响应仅为必须投递独答的布尔断言。"""
import json
import subprocess
import sys
from itertools import permutations, combinations
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import replay
from special.check import baseline, ALL, H

ORDERS = ["".join(p) for p in permutations("ABC")]


def phase(messages):
    current = None
    for kind, args in messages:
        if kind == "盘面":
            row = []
            for field in args:
                if field == ";":
                    if row[:2] == ["阶段", "="]:
                        assert len(row) == 3
                        current = row[2]
                    row = []
                else:
                    row.append(field)
            assert not row
    return current


def snapshot(q, live, end, log, n, order):
    public = []
    views = {}
    for edge in log[:n]:
        for m in edge["messages"]:
            if m["audience"] == ALL:
                public.append([m["kind"], m["args"]])
    for s in ALL:
        view = q("observe", live, seat=s)
        assert view == q("observe", end, length=n, seat=s), (order, n, s)
        messages, groups = [], []
        for edge in log[:n]:
            own = [[m["kind"], m["args"]] for m in edge["messages"] if s in m["audience"]]
            messages.extend(own)
            count = sum(k == "选择" for k, _ in own)
            if count:
                groups.append([count])
        assert view["messages"] == messages
        if s in H:
            for handle, opts in [(live, {}), (end, {"length": n})]:
                assert q("observeGrouped", handle, audience=s, **opts) == dict(
                    views=[view], choiceGroups=groups)
        letters = [a for k, a in messages if k == "字母"]
        assert letters == ([] if n < 3 or s == "J" else [[order[int(s)]]])
        views[s] = (view, groups)
    initial = views["0"][0]["initial"]
    assert initial["secret"] is None and initial["m"] == "LL" and initial["talk"] == 0
    assert all(views[s][0]["initial"] == initial for s in H)
    assert dict(views["J"][0]["initial"], secret=None) == initial
    return (initial, public), views


def trial(q, order, correct):
    name = "癸对" if correct else "癸转"
    _, config, moves, _ = next(c for c in replay.fixtures() if c[0] == name)
    actor = str(order.index("C"))
    others = [s for s in H if s != actor]
    moves[1]["draw"]["order"] = order
    moves[16]["pick"]["group"] = [actor]
    for move in moves[17:]:
        move["pick"]["group"] = others
    start = q("initialize", config=config)["id"]
    run = q("expand", start, labels=moves)
    labels = run["labels"]
    assert len(labels) == (98 if correct else 111)
    assert [x for x in labels if x != "auto"] == moves
    end = run["result"]["id"]
    log = q("state", end)["log"]
    assert [e["label"] for e in log] == labels
    assert log[2]["messages"] == [dict(kind="字母", audience=[s], args=[c])
                                 for s, c in zip(H, order)]
    winners = [actor] if correct else others
    assert q("outcome", end) == winners
    assert q("domain", end) == dict(mode="终局", group=[], discussion=[], labels=[])
    live = start
    cuts = {}
    for n in range(len(log) + 1):
        if n in (0, 2, 3, 96, 97, 98, 99, len(log)) or (
                n < len(log) and labels[n] != "auto"):
            p, v = snapshot(q, live, end, log, n, order)
            menu = q("domain", live)
            cuts[n] = p, v, menu
            assert (phase(p[1]) == "C推理") == (n == 97)
            for s in ALL:
                own_c = ["字母", ["C"]] in v[s][0]["messages"]
                notify = phase(p[1]) == "C推理" and own_c
                solo = any(isinstance(x, dict) and
                           x.get("pick", {}).get("arg", {}).get("choice", {}).get("name") == "推理"
                           for x in menu.get("labels", []))
                assert notify == (solo and s in menu["group"]), (order, n, s)
            if n < len(log) and labels[n] != "auto":
                if "draw" in labels[n]:
                    assert menu["mode"] == "抽" and not menu["group"]
                    assert menu["labels"] == [dict(draw=dict(order=o)) for o in ORDERS]
                else:
                    assert menu["mode"] == "选" and menu["group"] == labels[n]["pick"]["group"]
                    assert menu["discussion"] == (H if n == 0 else others if n >= 99 else [])
        if n < len(log):
            step = q("step", live, label=labels[n])
            assert step["entry"] == log[n]
            live = step["id"]
    assert q("outcome", live) == winners
    assert cuts[2][0] == cuts[3][0] and cuts[2][1]["J"] == cuts[3][1]["J"]
    assert cuts[96][2]["mode"] == "自动" and phase(cuts[96][0][1]) == "轮末"
    p, v, menu = cuts[97]
    assert p[1] == cuts[96][0][1] + [["盘面", ["阶段", "=", "C推理", ";"]]]
    assert not any(k in ("资格", "C推理", "整组判定", "字母", "终局") for k, a in p[1])
    raw = menu["labels"]
    assert len(raw) == 6 and all(x["pick"]["group"] == [actor] for x in raw)
    args = [x["pick"]["arg"] for x in raw]
    assert moves[16] in raw
    report = [["C推理", [actor, "医生" if correct else "男学生"]],
              ["整组判定", ["正确" if correct else "错误"]]]
    if correct:
        report.append(["终局", winners])
    report.append(["盘面", ["阶段", "=", "终局" if correct else "决战准备", ";"]])
    assert cuts[98][0][1] == p[1] + report
    assert log[97]["messages"] == [dict(kind=k, args=a, audience=ALL) for k, a in report]
    assert log[96]["messages"] == [dict(kind="盘面", args=p[1][-1][1], audience=ALL)]
    assert len({json.dumps(arg, sort_keys=True) for arg in args}) == 6
    assert all(arg["choice"]["name"] == "推理" and len(arg["choice"]["args"]) == 1
               for arg in args)
    if not correct:
        assert cuts[98][2] == dict(mode="自动", labels=["auto"], group=[], discussion=[])
        delta = cuts[99][0][1][len(p[1])+len(report):]
        assert [k for k, a in delta] == ["盘面", "资格", "复原"]
        assert delta[1][1] == others and phase(delta) == "答题"
    return cuts, args


def main():
    baseline()
    results = {}
    for order in ORDERS:
        with subprocess.Popen([replay.exe], stdin=-1, stdout=-1, encoding="utf8") as proc:
            def q(op, id=0, **kwargs):
                print(json.dumps(dict(op=op, id=id, **kwargs)), file=proc.stdin, flush=True)
                return json.loads(proc.stdout.readline())["ok"]

            a, args = trial(q, order, True)
            b, other = trial(q, order, False)
            assert args == other and all(a[n] == b[n] for n in a if n <= 97)
            results[order] = a, args
            print(order, "独答", a[97][2]["group"], "错后资格", b[99][2]["group"], flush=True)
    for x, y in combinations(ORDERS, 2):
        a, args = results[x]
        b, other = results[y]
        assert args == other
        for n in a:
            if n > 97:
                continue
            assert a[n][0] == b[n][0]
            for s in ALL:
                same = n < 3 or s == "J" or x[int(s)] == y[int(s)]
                assert (a[n][1][s] == b[n][1][s]) == same
                if same and n == 97:
                    assert (s in a[n][2]["group"]) == (s in b[n][2]["group"])
        if x.index("C") != y.index("C"):
            assert not any(t in b[97][2]["labels"] for t in a[97][2]["labels"])
            assert a[98][0] != b[98][0]
            # 交换两席后，另一等待席和 J 不能从等待原因读出真实组。
            for s in ALL:
                if a[97][1][s] == b[97][1][s]:
                    assert s not in a[97][2]["group"] + b[97][2]["group"]
        else:
            assert a[98][0] == b[98][0]
    print("十二局、十五对通过。独答前公开同观，六个匿名参数一致。")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("必须启用断言")
    main()


