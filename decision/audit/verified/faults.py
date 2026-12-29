"""原人工故障在新入口的复现。所有补丁只在本测试进程内生效。"""
from contextlib import closing
from time import perf_counter
from unittest.mock import patch

from check import VerifiedHost, ref


def fixture():
    return next((c, m) for name, c, m in ref.paths() if name == "基础011")


def rejected(host, action):
    session = host._session
    try:
        action()
    except (RuntimeError, ValueError, TypeError):
        assert session._ticket is None and session._current is None
        assert not host._frames and host._process.poll() is not None
    else:
        raise AssertionError("故障后未关闭")


def damage(mode):
    config, moves = fixture()
    with closing(VerifiedHost(config)) as host:
        for move in moves[:2 if mode == "同步错众" else 13]:
            host.advance(move)
        h = host._frames[-1].handle
        real = host._engine.call
        data = real("state", id=h)
        msgs = [m for edge in data["log"] for m in edge["messages"]]
        if mode == "同步错众":
            next(m for m in msgs if m["kind"] == "初区")["audience"] = ref.ALL
        else:
            assert len(data["log"]) == 58
            row = ["角色", "手下", "=", "学校", "活", ";"]
            args = next(m["args"] for m in msgs if m["kind"] == "盘面" and "手下" in m["args"])
            i = next(i for i in range(len(args)) if args[i:i+6] == row)
            del args[i:i+6]

        def altered(op, **kw):
            if op == "state":
                return data
            result = real(op, **kw)
            if op == "observe":
                result["messages"] = [[m["kind"], m["args"]] for m in msgs
                                      if kw["seat"] in m["audience"]]
            return result

        ticket = host.select("0")
        assert bool(ticket) == (mode == "同步错众")
        # 58 原本整类无票，验证不会借同步删行新开窗口。
        with patch.object(host._engine, "call", altered), patch.object(
                host._session._cache, "prepare", side_effect=AssertionError("提前缓存")):
            if ticket:
                rejected(host, lambda: host.deliver(ticket, "0"))
            else:
                rejected(host, lambda: host.select("0"))


def lifecycle():
    c, moves = fixture()
    from copy import deepcopy
    swapped = deepcopy(c)
    left, right = swapped["roster"][2:4]
    left["role"], right["role"] = right["role"], left["role"]
    with closing(VerifiedHost(c)) as a, closing(VerifiedHost(swapped)) as b:
        assert a._frames[0].handle == b._frames[0].handle
        assert a._initial["J"] != b._initial["J"]
        t, u = a.select("0"), b.select("0")
        batch = a.inputs(t, "0")
        assert batch and batch == b.inputs(u, "0")
        assert not a.inputs(u, "0") and not b.deliver(t, "0")
        assert not a.inputs(t, "J")
        newer = a.select("1")
        assert newer and not a.deliver(t, "0")
        a.advance(moves[0])
        assert not a.inputs(newer, "1") and not a.select("J")
        assert a.review() is None and a._session._ticket is None
        a.undo()
        assert not a.deliver(newer, "1")
        active = a.select("0")
        assert all(x is y for x, y in zip(batch, a.inputs(active, "0"), strict=True))
        assert active is not t and not a.inputs(t, "0")
        assert not a.select("无") and not a.inputs(active, "0")
        a.advance(moves[0])
        a.advance(moves[1])
        v = a.select("0")
        assert v
        with patch.object(a._engine, "call", wraps=a._engine.call) as spy:
            assert a.inputs(v, "0")
            ops = [call.args[0] for call in spy.call_args_list]
            assert ops.count("state") == 1 and ops.count("observe") == 4
        a.review()
        assert a.deliver(v, "0") and not hasattr(a, "refresh")
        rejected(a, lambda: a.select(a._frames[0].handle, "0"))
        assert b.inputs(u, "0")


def fault(mode):
    c, moves = fixture()
    with closing(VerifiedHost(c)) as host:
        real = host._engine.call
        if mode in ("回看", "旧句柄", "旧帧替换"):
            for move in moves[:2]:
                host.advance(move)
        t = host.select("0")
        assert t
        first = host._frames[0].handle

        def inject(op, **kw):
            if op == mode or (mode == "回看" and op == "observe"):
                raise RuntimeError("模拟故障")
            data = real(op, **kw)
            if mode == "旧帧替换" and op in ("state", "observe", "domain"):
                return real(op, **dict(kw, id=first))
            if op == "expand":
                if mode == "内点":
                    data["result"] = real("step", id=first, label=moves[0])
                    data["labels"] = moves[:1]
                if mode == "旧句柄":
                    data["result"]["id"] = first
                if mode == "截尾":
                    data["labels"].pop()
                if mode == "改首项":
                    data["labels"][0] = "auto"
            if op == "step" and mode == "坏回执":
                data["entry"]["messages"].clear()
            if op == "observe" and mode == "单列" and kw["seat"] == "2":
                data["messages"].append(["未知", []])
            return data

        with patch.object(host._engine, "call", inject):
            if mode == "回看":
                rejected(host, host.review)
            elif mode in ("单列", "state", "observe", "domain", "旧帧替换"):
                rejected(host, lambda: host.inputs(t, "0"))
            elif mode == "过期":
                host._process.terminate()
                host._process.wait()
                rejected(host, lambda: host.deliver(t, "0"))
            else:
                rejected(host, lambda: host.advance(moves[2 if mode == "旧句柄" else 0]))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("需要开启断言")
    start = perf_counter()
    lifecycle()
    damage("同步错众")
    damage("同步删行")
    modes = "内点 旧句柄 旧帧替换 截尾 改首项 坏回执 单列 state observe domain expand step 回看 过期".split()
    for mode in modes:
        fault(mode)
    print("生命周期通过，故障关闭", 2+len(modes), "秒", round(perf_counter()-start, 2))

