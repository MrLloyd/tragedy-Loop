"""正式离线重放，只输出计数。"""
import json
import sys
from collections import Counter
from contextlib import closing
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[3]))
from decision.audit.j_window.check import samples, H
from decision.audit.verified_review.check import fixture, stopped
from decision.visibility.verified import VerifiedHost
from decision.visibility.planning import PlanningSession
from decision.visibility.values import Input, VERSION
from preview.native import Engine

stats = Counter()


def check_batch(host, ticket, frame):
    raw, = host.inputs(ticket, "J")
    view = host._engine.call("observe", id=frame.handle, seat="J")
    groups, actions, count = [], [], 0
    for saved in frame.entries:
        edge = json.loads(saved)
        label = edge["label"]
        if isinstance(label, dict) and label.get("pick", {}).get("group") == ["J"]:
            actions.append([count, label["pick"]["arg"]])
        own = [m["kind"] for m in edge["messages"] if "J" in m["audience"]]
        if "选择" in own:
            groups.append([own.count("选择")])
        count += len(own)
    assert json.loads(raw) == dict(view, scope="J", task=["手下初区", ["J"], "J"],
                                  settings=[VERSION, "投影1", "输入1", "无分布", 0, 0],
                                  groups=groups, actions=actions)
    assert host.deliver(ticket, "J") == ("手下初区", ("J",))
    assert not host._session.inputs(ticket, "J")
    for s in H:
        assert not host.inputs(ticket, s) and not host.deliver(ticket, s)
    return raw


def closed_h(host):
    before = dict(host._private_cache.buckets)
    for s in H:
        assert host.select(s) is None
        snap = host._session._current
        assert not snap.notice(s) and not host._session.permits(snap, s)
        assert not host.inputs(None, s) and not host.deliver(None, s)
    assert before == host._private_cache.buckets
    return snap.record.public, snap.status, snap.window, snap.payloads


def trace(c, moves):
    with closing(VerifiedHost(c, offline_j_private=True)) as host:
        stats["路径"] += 1
        collision = old = None
        for move in [*moves, None]:
            frame = host._frames[-1]
            menu = json.loads(frame.menu)
            now = host._engine.call("state", id=frame.handle)["now"]
            expected = now["pc"] == "手下初区"
            stats[menu["mode"]] += 1
            if old:
                assert not host.inputs(old, "J")
            if collision:
                assert now["pc"] == "商议" and closed_h(host) == collision
                stats["同观对"] += 1
                collision = None
            ticket = host.select("J")
            assert (host.deliver(ticket, "J") == ("手下初区", ("J",))) == expected
            if expected:
                stats["初区"] += 1
                old = ticket
                check_batch(host, ticket, frame)
                if now["loop"] > 1:
                    stats["续轮"] += 1
                    if c.get("d") == 1:
                        collision = closed_h(host)
                        assert not host.inputs(ticket, "J")
            if move is None:
                break
            host.advance(move)
        assert collision is None


def lifecycle():
    c, m = fixture()
    with closing(VerifiedHost(c)) as default, closing(VerifiedHost(c, offline_j_private=True)) as h:
        default.advance(m[0])
        assert default.select("J") is None
        low = PlanningSession.offline(h._engine)
        inner = h._engine.call("step", id=h._frames[0].handle, label=m[0])["id"]
        assert low.select(low.refresh(inner), "J") is None
        h.advance(m[0])
        assert low.select(low.refresh(h._frames[-1].handle), "J") is None
        first = h.select("J")
        batch = h.inputs(first, "J")
        h.review()
        assert h.inputs(first, "J") == batch and not default.inputs(first, "J")
        second = h.select("J")
        assert not h.inputs(first, "J") and h.inputs(second, "J") == batch
        assert h.select("未知") is None and not h.inputs(second, "J")
        last = h.select("J")
        h.advance(m[1])
        h.review()
        assert not h.inputs(last, "J")
        h.undo()
        assert not h.inputs(last, "J") and h.inputs(h.select("J"), "J") == batch
        with patch.object(h._engine, "call", side_effect=RuntimeError):
            stopped(h, lambda: h.deliver(last, "J"))
        assert h._grant is None


def collisions():
    # 强制两轮同桶。同区重复实收不合并，复核两端的 H 输出。
    c, moves = fixture()
    with patch.object(Input, "__hash__", return_value=0), closing(
            VerifiedHost(c, offline_j_private=True)) as h:
        h.advance(moves[0])
        first = h.inputs(h.select("J"), "J")
        for move in moves[1:12]:
            h.advance(move)
        second = h.inputs(h.select("J"), "J")
        assert first and second and first != second
        assert len(h._private_cache.buckets["J", 0]) == 2
        assert closed_h(h)
        h.advance(moves[12])
        reports = [args for k, args in h._session._current.record.author.messages if k == "初区"]
        assert reports == [("学校",), ("学校",)] and h.select("J") is None
        closed_h(h)
        h.undo()
        assert h.inputs(h.select("J"), "J") == second

    # 无卡时即使真实域查询被持续替换成完整四区，也不能创造任务。
    c, moves = fixture("基础000")
    with closing(VerifiedHost(c, offline_j_private=True)) as h:
        call = h._engine.call

        def forged(op, **kw):
            if op == "domain":
                return dict(mode="选", group=["J"], discussion=[], labels=[
                    {"pick": {"group": ["J"], "arg": {"area": {"z": z}}}}
                    for z in ("医院", "神社", "都市", "学校")])
            return call(op, **kw)

        with patch.object(h._engine, "call", forged):
            h.advance(moves[0])
            t = h.select("J")
            assert h.deliver(t, "J") != ("手下初区", ("J",))
            assert not h._private_cache.buckets


def faults():
    c, m = fixture()
    original = Engine.call

    def missing(engine, op, **kw):
        result = original(engine, op, **kw)
        if op in ("observe", "observeGrouped"):
            view = result if op == "observe" else result["views"][0]
            view["initial"]["rules"].pop()
        return result

    with patch.object(Engine, "call", missing), closing(VerifiedHost(c, offline_j_private=True)) as h:
        h.advance(m[0])
        stopped(h, lambda: h.select("J"))
        assert not h._private_cache.buckets
        stats["故障"] += 1

    with closing(VerifiedHost(c, offline_j_private=True)) as h:
        h.advance(m[0])
        assert h.select("J")
        saved = h._private_cache.buckets
        call = h._engine.call

        def wrong_audience(op, **kw):
            result = call(op, **kw)
            if op in ("step", "expand", "state"):
                entry = (result["log"][-1] if op == "state" else
                         result["entry"] if op == "step" else result["result"]["entry"])
                for msg in entry["messages"]:
                    if msg["kind"] == "初区":
                        msg["audience"] = ["J", *H]
            return result

        with patch.object(h._engine, "call", wrong_audience):
            stopped(h, lambda: h.advance(m[1]))
        assert h._private_cache.buckets is saved and h._grant is None
        stats["故障"] += 1

    for fault in ("mode", "group", "discussion", "截尾", "逆序", "参数", "多项", "编码"):
        with closing(VerifiedHost(c, offline_j_private=True)) as h:
            call = h._engine.call

            def altered(op, **kw):
                result = call(op, **kw)
                if op == "domain":
                    if fault in ("mode", "group", "discussion"):
                        result[fault] = {"mode": "抽", "group": H, "discussion": H}[fault]
                    elif fault == "截尾":
                        result["labels"].pop()
                    elif fault == "逆序":
                        result["labels"].reverse()
                    elif fault == "参数":
                        result["labels"][1]["pick"]["arg"]["area"]["z"] = "远方"
                    elif fault == "多项":
                        result["labels"][0]["pick"]["arg"]["extra"] = 0
                return result

            with patch.object(h._engine, "call", altered):
                h.advance(m[0])
                if fault == "编码":
                    with patch.object(Input, "encode", side_effect=RuntimeError):
                        stopped(h, lambda: h.select("J"))
                else:
                    stopped(h, lambda: h.select("J"))
                assert not h._private_cache.buckets and h._grant is None
                stats["故障"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("须开启断言")
    lifecycle()
    collisions()
    faults()
    for kind, c, moves in samples():
        if kind == "新" or (kind == "原" and c["m"] == "FS"):
            trace(c, moves)
    for name in ("基础011", "基础110", "基础111", "癸转私选"):
        trace(*fixture(name))
    assert stats["初区"] == 17 and stats["同观对"] == 2 and stats["故障"] == 10
    print(dict(stats))
