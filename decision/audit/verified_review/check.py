"""离线复核。只复用制作与外部标签，故障仅改变本进程收到的副本。"""
import json
import sys
from contextlib import closing
from copy import deepcopy
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[3]))
from decision.audit.later_guard.check import paths
from decision.visibility.verified import VerifiedHost
from decision.visibility.planning import PlanningSession

H = list("012")
ALL = ["J", *H]


def fixture(name="基础011"):
    return deepcopy(next((c, m) for n, c, m in paths() if n == name))


def stopped(host, operation):
    try:
        operation()
    except (ValueError, RuntimeError):
        assert not host._frames and host._process.poll() is not None
        assert host._session._ticket is host._session._current is None
        return
    raise AssertionError("应关闭")


def read(host, seat):
    t = host.select(seat)
    assert t is not None
    batch = host.inputs(t, seat)
    assert batch and all(type(x) is bytes for x in batch)
    return t, batch


def normal():
    c, moves = fixture()
    other = deepcopy(c)
    a, b = other["roster"][2:4]
    a["role"], b["role"] = b["role"], a["role"]
    with closing(VerifiedHost(c)) as x, closing(VerifiedHost(other)) as y:
        c["roster"].clear()
        old, first = read(x, "0")
        assert first == read(y, "0")[1]
        assert not y.deliver(old, "0")
        for move in moves[:4]:
            y.advance(move)
            x.advance(move)
            move.clear()
        t, batch = read(x, "J")
        author, = map(json.loads, batch)
        assert author["initial"] != json.loads(read(y, "J")[1][0])["initial"]
        assert author["scope"] == "J" and len(author["actions"]) == 2
        assert not x.inputs(old, "0") and not x.deliver(t, "1")
        x.review()
        assert x.deliver(t, "J") == ("剧作家放置", ("J",))
        x.advance(moves[4])
        assert not x.select("1")
        u, public = read(x, "0")
        obj, = map(json.loads, public)
        assert obj["initial"]["secret"] is None and not obj["actions"] and not obj["groups"]
        assert obj["task"] == ["主人公放置", ["0"], "0"]
        assert not any(k == "初区" for k, _ in obj["messages"])
        x.undo()
        assert not x.inputs(u, "0") and not x.inputs(t, "J")
        new, again = read(x, "J")
        assert new is not t and again[0] is batch[0]
        for move in moves[4:12]:
            x.advance(move)
        before = x._session._current.record
        assert len(x._frames[-1].entries) == 57
        for actor in (["J"], H):
            assert json.loads(x._frames[-1].menu)["group"] == actor
            assert not x._session._current.inputs
            assert all(x.select(s) is None for s in ALL)
            if actor == ["J"]:
                x.advance(moves[12])
        after = x._session._current.record
        assert before.public == after.public and before.author != after.author
        assert len(x._frames[-1].entries) == 58
        print("正常同观对 1，前缀引用", sum(len(f.entries) for f in x._frames))
    assert json.loads(batch[0]) == author


def synthetic(loss, common):
    c, moves = fixture()
    with closing(VerifiedHost(c)) as host:
        real = host._engine.call

        def change(messages):
            for msg in messages:
                if not loss and msg["kind"] == "初区":
                    msg["audience"] = ALL
                if loss and msg["kind"] == "盘面":
                    args = msg["args"]
                    for i in range(len(args)):
                        if args[i:i+6] == ["角色", "手下", "=", "学校", "活", ";"]:
                            del args[i:i+6]
                            break

        def altered(op, **kw):
            result = real(op, **kw)
            if op in ("state", "observe"):
                log = result["log"] if op == "state" else real("state", id=kw["id"])["log"]
                for edge in log:
                    change(edge["messages"])
                if op == "observe":
                    result["messages"] = [[m["kind"], m["args"]] for e in log
                                          for m in e["messages"] if kw["seat"] in m["audience"]]
            if common and op in ("step", "expand"):
                entry = result["entry"] if op == "step" else result["result"]["entry"]
                change(entry["messages"])
            return result

        end = 13 if loss else 2
        if not common:
            for move in moves[:end]:
                host.advance(move)
        low = PlanningSession.offline(host._engine)
        with patch.object(host._engine, "call", altered):
            if common:
                if loss:
                    # 必经 57，尚未选区，错误任务先入缓存，随后真域否决。
                    for move in moves[:11]:
                        host.advance(move)
                    cache = host._session._cache
                    prior = sum(map(len, cache.buckets.values()))
                    stopped(host, lambda: host.advance(moves[11]))
                    assert sum(map(len, cache.buckets.values())) == prior + 3
                    assert all(any(item.task.kind == "轮初商议" and
                                   any(k == "盘面" and "轮" in args for k, args in item.view.messages)
                                   for bucket in cache.buckets.values() for item, _ in bucket
                                   if item.scope == s) for s in H)
                    return
                for move in moves[:end]:
                    host.advance(move)
                t, batch = read(host, "0")
                assert host.deliver(t, "0") == ("轮初商议", tuple(H))
                assert batch is host._session._current.payloads
            else:
                snapshot = low.refresh(host._frames[-1].handle)
                batch = low.inputs(low.select(snapshot, "0"), "0")
                with patch.object(host._session._cache, "prepare") as prepare:
                    stopped(host, lambda: host.select("0"))
                    prepare.assert_not_called()
            assert len(batch) == 3
            for value in map(json.loads, batch):
                assert value["task"] == ["轮初商议", H, None]
                assert any(k == "初区" for k, _ in value["messages"]) == (not loss)
        low.close()


def ordering():
    c, moves = fixture()
    with closing(VerifiedHost(c)) as host:
        t, saved = read(host, "0")
        real = host._engine.call
        events = []

        def interrupt(op, **kwargs):
            events.append(op)
            assert host._session._ticket is t
            if op == "domain":
                raise RuntimeError("末次域读取失败")
            return real(op, **kwargs)

        cache = host._session._cache
        with patch.object(host._engine, "call", interrupt), patch.object(
                cache, "prepare", wraps=cache.prepare) as prepare:
            stopped(host, lambda: host.inputs(object(), "1"))
            assert events == ["observe", "observe", "state", "observe", "observe", "domain"]
            assert prepare.call_count == 3
    with closing(VerifiedHost(c)) as host:
        assert not host.inputs(t, "0")
        assert read(host, "0")[1] == saved
        def fail(op, **kwargs):
            assert op == "expand" and host._session._ticket is None
            raise RuntimeError("推进中断")

        with patch.object(host._engine, "call", fail):
            stopped(host, lambda: host.advance(moves[0]))


def boundaries():
    c, moves = fixture("己")
    with closing(VerifiedHost(c)) as host:
        for move in moves:
            host.advance(move)
        assert json.loads(host._frames[-1].menu)["mode"] == "终局"
        assert all(host.select(s) is None for s in ALL)
        host.review()
        stopped(host, lambda: host.advance(moves[0]))

    # 同一个合法首帧的四列被换成另一套合法制作的初见，日志和状态不动。
    from preview.native import Engine
    c, _ = fixture()
    other = deepcopy(c)
    other["talk"] = 1
    with closing(VerifiedHost(other)) as source:
        views = {s: source._engine.call("observe", id=source._frames[0].handle, seat=s)
                 for s in ALL}
    call = Engine.call

    def replace(engine, op, **kw):
        if op == "observe":
            return deepcopy(views[kw["seat"]])
        return call(engine, op, **kw)

    with patch.object(Engine, "call", replace), closing(VerifiedHost(c)) as host:
        t, batch = read(host, "0")
        assert json.loads(host._config)["talk"] == 0
        assert json.loads(batch[0])["initial"]["talk"] == 1
        assert host.deliver(t, "0") == ("首队长", tuple(H))
    print("正常终局 1，合成初见错配 1")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("请启用断言")
    normal()
    ordering()
    boundaries()
    for loss in (False, True):
        for common in (False, True):
            synthetic(loss, common)
    print("时序故障 2，低层误放 2，加固拦截 2，同源错众投递 1，同源漏报入缓存后关闭 1")
