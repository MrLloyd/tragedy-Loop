"""仅复用输入夹具。真控制只在验收进程中用作对照。"""
import json
import sys
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from contextlib import closing
from copy import deepcopy
from itertools import groupby
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[3]))
from decision.audit.later_guard.check import paths, replay
from decision.visibility.verified import VerifiedHost

H = ("0", "1", "2")
ALL = ("J", *H)
VERSION = "931c8fd1c8f11c7343ee024d41d5c6e35feb13c9b4d17411b91776fe335bf5fe"


def wire(x):
    return json.dumps(x, ensure_ascii=False, sort_keys=True, separators=(",", ":")).encode()


def area(z):
    return {"pick": {"group": ["J"], "arg": {"area": {"z": z}}}}


def cases():
    yield from paths()
    sample = deepcopy(replay.cases[19])
    c, moves = sample["config"], sample["inputs"]
    c["loops"] = 2
    c["roster"].append(dict(name="手下", origin=None, sources=[], role=dict(front="平民", back=None)))
    for i in (2, 9):
        moves[i]["pick"]["arg"]["play"]["targets"] = ["医院", "都市", "神社"]
    moves.insert(1, area("神社"))
    moves.append(area("医院"))
    yield "跨日", c, moves


def evidence(log, views):
    received = {s: [] for s in ALL}
    pub, actions, groups, zones = [], [], [], []
    panel = {"轮": "1", "日": "0", "阶段": "开局"}
    for edge in log:
        label = edge["label"]
        pick = label.get("pick") if isinstance(label, dict) else None
        if pick and pick["group"] == ["J"]:
            actions.append((len(received["J"]), pick["arg"]))
        reports, n = [], 0
        for m in edge["messages"]:
            k, a, seats = m["kind"], m["args"], m["audience"]
            for s in seats:
                received[s].append([k, a])
            if k == "初区":
                assert seats == ["J"]
                reports.append(a)
            if k == "选择" and "J" in seats:
                n += 1
            if set(seats) == set(ALL):
                pub.append([k, a])
                if k == "盘面":
                    assert a[-1] == ";"
                    for sep, tokens in groupby(a, lambda t: t == ";"):
                        row = list(tokens)
                        if not sep and row[0] in ("轮", "日", "阶段", "队长"):
                            key, eq, val = row
                            assert eq == "="
                            panel[key] = val
        if pick and "area" in pick["arg"]:
            assert pick["group"] == ["J"] and not n
            zones.append(pick["arg"]["area"]["z"])
            assert reports == [[zones[-1]]]
        else:
            assert not reports
        if n:
            groups.append([n])
    for s in ALL:
        assert received[s] == views[s]["messages"]
    return pub, actions, groups, zones, panel


def expected(now, menu, pub, views, hand):
    pc = now["pc"]
    if menu["mode"] != "选":
        return None
    if pc == "首队长":
        return "首队长", H, None
    if pc == "手下初区":
        assert menu == dict(mode="选", group=["J"], discussion=list(H) if now["talk"] else [],
                            labels=[area(z) for z in ("医院", "神社", "都市", "学校")])
        return "手下初区", ("J",), "J"
    if pc == "商议" and (now["loop"] == 1 or not hand):
        return "轮初商议", H, None
    if pc == "后手放置":
        return "剧作家放置", ("J",), "J"
    if pc in ("放置0", "放置1", "放置2"):
        actor = H[(int(now["leader"]) + int(pc[-1])) % 3]
        assert menu["group"] == [actor]
        return "主人公放置", H if now["talk"] else (actor,), actor
    if pc == "整组推理":
        return "匿名独答", (), None
    if pc == "答题" and pub[-1][0] == "复原":
        return "首题商议", tuple(menu["group"]), None


def run(case):
    name, c, moves = case
    count = Counter(路径=1)
    prev = None
    hand = any(x["name"] == "手下" for x in c["roster"])
    with closing(VerifiedHost(c, offline_j_private=True)) as host:
        for idx, move in enumerate([None, *moves]):
            if move is not None:
                host.advance(move)
            h = host._frames[-1].handle
            query = host._engine.call
            views = {s: query("observe", id=h, seat=s) for s in ALL}
            state = query("state", id=h)
            now, log = state["now"], state["log"]
            menu = query("domain", id=h)
            pub, actions, groups, zones, panel = evidence(log, views)
            p = views["0"]["initial"]
            j = views["J"]
            assert p["secret"] is None and all(views[s]["initial"] == p for s in H)
            assert j["initial"] == dict(p, secret=state["config"])
            assert j["initial"]["secret"]["roster"] == c["roster"]
            r = int(panel["轮"])
            assert (r, int(panel["日"]), panel["阶段"]) == (now["loop"], now["day"], now["phase"])
            if idx:
                assert panel["队长"] == now["leader"]
                assert pub[0] == ["盘面", ["队长", "=", str(moves[0]["pick"]["arg"]["leader"]["i"]), ";"]]
            pending = hand and "队长" in panel and len(zones) == r-1 and panel["阶段"] == (
                "开局" if r == 1 else "商议")
            assert pending == (now["pc"] == "手下初区")
            task = expected(now, menu, pub, views, hand)
            key = wire([pub, [views[s] for s in H]])
            if prev is not None:
                assert prev == key and now["pc"] == "商议" and task is None
                count["同观对"] += 1
            prev = key if pending and r > 1 and p["d"] == 1 else None
            if pending:
                count["首窗" if r == 1 else "续窗"] += 1
                if name == "跨日" and r == 2:
                    assert now["day"] == 2
                    count["日二"] += 1
            # 非投递点同样检查本人记录，避免只在窗口发现丢报。
            author = host._session._current.record.author
            assert wire([json.loads(author.initial), author.messages, author.groups,
                         [(i, json.loads(a)) for i, a in author.actions]]) == wire(
                         [j["initial"], j["messages"], groups, actions])
            count[menu["mode"]] += 1
            count["停点"] += 1
            for s in ALL:
                ticket = host.select(s)
                ok = bool(task and (s in task[1] or (not task[1] and s in H and
                          ["字母", ["C"]] in views[s]["messages"])))
                assert bool(ticket) == ok, (name, idx, now["pc"], s, task)
                if not ok:
                    count["拒绝"] += 1
                    continue
                slots = task[1] or ("匿名",)
                own = s == "J"
                batch = tuple(wire(dict(scope=x, settings=[VERSION, "投影1", "输入1", "无分布", 0, 0],
                                        task=task, initial=j["initial"] if own else p,
                                        messages=j["messages"] if own else pub,
                                        groups=groups if own else [], actions=actions if own else []))
                              for x in slots)
                assert host.inputs(ticket, s) == batch
                assert host.deliver(ticket, s) == (task[0], slots)
                count[task[0]] += 1
                count["J槽" if own else "H槽"] += len(batch)
        count.update(边=len(log), 初区报=len(zones), 同区=sum(a == b for a,b in zip(zones,zones[1:])),
                     选择重数=sum(g[0] for g in groups), 本人提交=len(actions))
    print(name, count["停点"], flush=True)
    return count


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("请开启断言")
    with ThreadPoolExecutor(max_workers=2) as pool:
        total = sum(pool.map(run, list(cases())), Counter())
    print(dict(total))
    assert total["路径"] == 32 and total["同观对"] == 17 and total["日二"] == 1
