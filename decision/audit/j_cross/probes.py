"""正常路径、越过宿主的调用和进程内故障分别计数。"""
import json
from contextlib import closing
from copy import deepcopy
from hashlib import sha256
from unittest.mock import patch

from check import H, VerifiedHost, area, cases, wire
from decision.visibility.values import Input
from decision.visibility.verified import _CATALOGS
from preview.native import Engine


def fixture():
    return next((c, m) for name, c, m in cases() if name == "基础111")


def private(c):
    return closing(VerifiedHost(c, offline_j_private=True))


def denied(host, t, seat="J"):
    assert host.inputs(t, seat) is None and host.deliver(t, seat) is None


def stopped(host, call):
    try:
        call()
    except (ValueError, RuntimeError):
        assert not host._frames and host._session._current is None and host._grant is None
        assert host._process.poll() is not None
    else:
        raise AssertionError("预期关闭")


def leaders():
    modules = set()
    for _, c, moves in cases():
        if c["m"] in modules or not any(x["name"] == "手下" for x in c["roster"]):
            continue
        modules.add(c["m"])
        with private(c) as host:
            h = host._frames[0].handle
            q = host._engine.call
            first = q("observe", id=h, seat="0")["initial"]
            catalog = [first[k] for k in ("rules", "roles", "incidents")]
            assert sha256(wire(catalog)).hexdigest() == _CATALOGS[c["m"]]
            labels = q("domain", id=h)["labels"]
            assert [x["pick"]["arg"]["leader"]["i"] for x in labels] == [0, 1, 2]
            for move in labels:
                mid = q("step", id=h, label=move)["id"]
                assert q("domain", id=mid)["mode"] == "自动"
                host.advance(move)
                end = host._frames[-1].handle
                assert q("observe", id=mid, seat="J") == q("observe", id=end, seat="J")
                assert q("state", id=end)["log"][-1]["label"] == "auto"
                t = host.select("J")
                assert t and host.deliver(t, "J") == ("手下初区", ("J",))
                host.undo()
                denied(host, t)
    assert len(modules) == 9
    print("九目录及三种首队长，27 对内外同观通过")


def lifecycle():
    c, moves = fixture()
    with private(c) as host:
        t0 = host.select("0")
        assert t0
        host.advance(moves[0])
        denied(host, t0, "0")
        t = host.select("J")
        batch = host.inputs(t, "J")
        assert batch
        host.review()
        assert host.inputs(t, "J") == batch
        for s in H:
            denied(host, t, s)
            assert host.select(s) is None
            denied(host, t)
            t = host.select("J")
        old = t
        t = host.select("J")
        denied(host, old)
        assert host.inputs(t, "J") == batch
        for z in ("神社", "医院", "都市", "学校"):
            host.advance(area(z))
            denied(host, t)
            u = host.select("1")
            assert u and host.deliver(u, "1") == ("轮初商议", H)
            host.undo()
            denied(host, u, "1")
            denied(host, t)
            t = host.select("J")
            assert host.inputs(t, "J") == batch
        assert sum(map(len, host._private_cache.buckets.values())) == 1
        host.close()
        stopped(host, lambda: host.inputs(t, "J"))
    with private(c) as other:
        other.advance(moves[0])
        fresh = other.select("J")
        denied(other, t)
        assert fresh is not t and other.inputs(fresh, "J") == batch
    print("回看、切席、重领、四区撤回、关闭及跨局通过")


def mixed():
    c, moves = fixture()
    with private(c) as host:
        host.advance(moves[0])
        t = host.select("J")
        low = host._session
        denied(low, t)
        assert low.select(low._current, "0") is None
        assert host.deliver(t, "J") == ("手下初区", ("J",))
        low.refresh(host._frames[-1].handle)
        denied(host, t)
        t = host.select("J")
        assert host.select("0") is None
        denied(host, t)
    print("越过宿主切席保留私票，同值刷新或宿主切席撤销")


def cache():
    c, moves = fixture()
    with patch.object(Input, "__hash__", return_value=1), private(c) as host:
        first = None
        for move in moves:
            host.advance(move)
            if json.loads(host._frames[-1].entries[-1])["after"]["pc"] != "手下初区":
                continue
            cache = host._private_cache
            if first is None:
                first = host.inputs(host.select("J"), "J")
                continue
            second = host.inputs(host.select("J"), "J")
            assert second != first and len(cache.buckets) == 1
            assert [v for _, v in cache.buckets["J", 1]] == [first[0], second[0]]
            assert all(x.task.kind != "手下初区" for bucket in host._session._cache.buckets.values()
                       for x, _ in bucket)
            saved = deepcopy(cache.buckets)
            host.undo()
            # 恢复祖先后再次推进相同标签，命中完整值。
            host.advance(move)
            assert host.inputs(host.select("J"), "J") == second
            assert cache.buckets == saved
            break
        else:
            raise AssertionError("未见续轮")
    print("私桶碰撞、同值恢复和公开桶隔离通过")


def duplicate():
    """同源重复首轮初区，检测是否静默漏发续轮票。"""
    c, moves = fixture()
    with private(c) as host:
        original = host._engine.call

        def alter(op, **kw):
            result = original(op, **kw)
            if op == "observe" and kw["seat"] == "J":
                column = result["messages"]
                for i, item in enumerate(column):
                    if item[0] == "初区":
                        column.insert(i, item)
                        break
            if op in ("step", "expand", "state"):
                edges = result["log"] if op == "state" else [
                    result["entry"] if op == "step" else result["result"]["entry"]]
                for edge in edges:
                    for i, item in enumerate(edge["messages"]):
                        if item["kind"] == "初区":
                            edge["messages"].insert(i, item)
                            break
            return result

        with patch.object(host._engine, "call", alter):
            for move in moves:
                host.advance(move)
                frame = host._frames[-1]
                now = original("state", id=frame.handle)["now"]
                if now["pc"] != "手下初区":
                    continue
                if now["loop"] == 1:
                    assert host.select("J")
                    continue
                assert sum(k == "初区" for k, _ in host._session._current.record.author.messages) == 2
                assert host.select("J") is None and host._frames
                assert sum(map(len, host._private_cache.buckets.values())) == 1
                print("同源重复首报，续窗静默拒绝")
                return
    raise AssertionError("未到续窗")


def damaged(kind):
    c, moves = fixture()
    original = Engine.call

    def alter(engine, op, **kw):
        result = original(engine, op, **kw)
        if kind == "目录":
            if op in ("observeGrouped", "observe"):
                view = result["views"][0] if op == "observeGrouped" else result
                view["initial"]["rules"].reverse()
        elif kind == "尾" and op == "expand":
            result["labels"][-1] = moves[0]
        elif kind == "截域" and op == "domain" and result.get("group") == ["J"]:
            result["labels"].pop()
        elif kind in ("伪报", "断行", "重复键"):
            # 共同篡改自动 02 的回执和所有后续回查，原引擎不写入。
            msg = dict(kind="选择", args=["伪报"], audience=["J"])
            if kind != "伪报":
                args = ["日", "=", "0"]
                if kind == "重复键":
                    args = (args + [";"]) * 2
                msg = dict(kind="盘面", args=args, audience=["J", *H])
            if op == "observe" and result["messages"] and kw["seat"] in msg["audience"]:
                result["messages"].append([msg["kind"], msg["args"]])
            if op in ("step", "expand", "state"):
                edges = result["log"] if op == "state" else [
                    result["entry"] if op == "step" else result["result"]["entry"]]
                for edge in edges:
                    if edge["label"] == "auto":
                        edge["messages"].append(msg)
        return result

    with patch.object(Engine, "call", alter), private(c) as host:
        if kind in ("断行", "重复键", "尾"):
            stopped(host, lambda: host.advance(moves[0]))
        else:
            host.advance(moves[0])
            if kind == "伪报":
                t = host.select("J")
                data, = host.inputs(t, "J")
                assert json.loads(data)["groups"] == [[1]]
                assert json.loads(data)["messages"][-1] == ["选择", ["伪报"]]
                assert host.deliver(t, "J") == ("手下初区", ("J",))
                return
            if kind == "编码":
                with patch.object(Input, "encode", side_effect=RuntimeError):
                    stopped(host, lambda: host.select("J"))
            else:
                stopped(host, lambda: host.select("J"))
        assert not host._private_cache.buckets


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("请开启断言")
    leaders()
    lifecycle()
    mixed()
    cache()
    duplicate()
    for mode in ("尾", "断行", "重复键", "目录", "截域", "编码", "伪报"):
        damaged(mode)
        print(mode, "复现同源失真" if mode == "伪报" else "关闭")
