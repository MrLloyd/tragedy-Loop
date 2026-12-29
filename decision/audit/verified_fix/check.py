"""从根目录执行。故障只作用于本进程收到的副本。"""
import json
import sys
from contextlib import closing, contextmanager
from copy import deepcopy
from pathlib import Path
from time import perf_counter
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[3]))
from decision.audit.verified_review.check import ALL, fixture, normal, read, stopped
from decision.visibility import _Cache, Input
from decision.visibility.verified import VerifiedHost
from preview.native import Engine


@contextmanager
def no_write(host):
    previous = deepcopy(host._session._cache.buckets) if host._session else {}
    with patch.object(_Cache, "batch", side_effect=AssertionError("提前提交")), patch.object(
            _Cache, "prepare", side_effect=AssertionError("提前准备")):
        yield
    assert host._session._cache.buckets == previous


def opening():
    c, _ = fixture()
    with closing(VerifiedHost(dict(c, talk=1))) as source:
        views = {s: source._engine.call("observe", id=source._frames[0].handle, seat=s)
                 for s in ALL}
    call = Engine.call
    for fault in ("四列", "m", "talk", "loops", "days", "d", "calendar", "目录",
                  "J", "H", "制作", "状态", "省写标记"):
        def replace(engine, op, **kw):
            if op == "observe" and fault == "四列":
                return deepcopy(views[kw["seat"]])
            result = call(engine, op, **kw)
            if op == "state":
                if fault == "制作":
                    result["config"]["title"] += "!"
                if fault == "状态":
                    result["now"]["talk"] = False
                if fault == "省写标记":
                    result["now"]["dProvided"] = False
            if op in ("observe", "observeGrouped"):
                initial = (result if op == "observe" else result["views"][0])["initial"]
                if fault == "J" and kw.get("seat") == "J":
                    initial["secret"]["title"] += "!"
                elif fault == "H" and kw.get("seat") == "1":
                    initial["secret"] = {}
                elif fault == "目录" and op == "observe":
                    initial["roles"].clear()
                elif fault in ("m", "talk", "loops", "days", "d", "calendar"):
                    initial[fault] = {"m": "LL", "talk": 1, "d": True,
                                      "calendar": []}.get(fault, 99)
            return result

        host = VerifiedHost.__new__(VerifiedHost)
        host._session = None
        with closing(host), no_write(host), patch.object(Engine, "call", replace):
            stopped(host, lambda: host.__init__(c))


def synthetic(loss):
    # 沿用 verified_review/check.py 的 change、altered，覆盖逐边共同损坏。
    common = True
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


        lengths = []
        def tracked(op, **kw):
            result = altered(op, **kw)
            if op == "state":
                lengths.append(len(result["log"]))
            return result

        with patch.object(host._engine, "call", tracked):
            index = 11 if loss else 1
            for move in moves[:index]:
                host.advance(move)
            with no_write(host):
                with patch.object(host._session, "_query", wraps=host._session._query) as spy:
                    stopped(host, lambda: host.advance(moves[index]))
                ops = [x.args[0] for x in spy.call_args_list]
                if loss:
                    assert lengths[-1] == 57 and ops[-1] == "domain"
                else:
                    assert ops[-1] == "state"


def ordering():
    c, moves = fixture()
    with closing(VerifiedHost(c)) as host:
        t, saved = read(host, "0")
        real = host._engine.call
        events = []

        def interrupt(op, **kw):
            events.append(op)
            if op == "domain":
                raise RuntimeError("域中断")
            return real(op, **kw)

        with no_write(host), patch.object(host._engine, "call", interrupt):
            stopped(host, lambda: host.inputs(object(), "1"))
            assert events == ["observe", "observe", "state", "observe", "observe", "domain"]

    with closing(VerifiedHost(c)) as host:
        assert not host.inputs(t, "0") and read(host, "0")[1] == saved
        host.advance(moves[0])
        with no_write(host):
            host.review()
            assert all(host.select(s) is None for s in ALL)
            real = host._engine.call

            def malformed(op, **kw):
                data = real(op, **kw)
                if op == "domain":
                    data["labels"].pop()
                return data

            with patch.object(host._engine, "call", malformed):
                stopped(host, lambda: host.advance(moves[1]))

    with closing(VerifiedHost(c)) as host:
        host.advance(moves[0])
        cache = host._session._cache
        prior = deepcopy(cache.buckets)
        encode = Input.encode
        seen = []

        def fail_second(value):
            seen.append(value.scope)
            if len(seen) == 2:
                raise RuntimeError("第二槽编码中断")
            return encode(value)

        with patch.object(Input, "encode", fail_second):
            stopped(host, lambda: host.advance(moves[1]))
        assert seen == ["0", "1"] and cache.buckets == prior


def replay():
    for name in ("癸转", "己"):
        c, moves = fixture(name)
        with closing(VerifiedHost(c)) as host:
            if name == "癸转":
                assert "d" not in c and json.loads(host._config)["d"] is None
            draw = anonymous = False
            for move in moves:
                host.advance(move)
                menu = json.loads(host._frames[-1].menu)
                if menu["mode"] == "抽":
                    draw = True
                    assert all(host.select(s) is None for s in ALL)
                if name == "癸转" and len(host._frames[-1].entries) == 97:
                    anonymous = True
                    for s in ALL:
                        ticket = host.select(s)
                        assert bool(ticket) == (s in menu["group"])
                        if ticket:
                            obj, = map(json.loads, host.inputs(ticket, s))
                            assert obj["scope"] == "匿名" and obj["initial"]["secret"] is None
            if name == "癸转":
                assert draw and anonymous
            else:
                assert menu["mode"] == "终局"
                assert all(host.select(s) is None for s in ALL)
                with no_write(host):
                    host.review()
                    stopped(host, lambda: host.advance(moves[0]))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("请启用断言")
    start = perf_counter()
    opening()
    synthetic(False)
    synthetic(True)
    ordering()
    normal()
    replay()
    print("初见及状态 13，错众、57 边、域中断、表决截尾、批次原子性、重放、LL 和终局通过",
          round(perf_counter() - start, 2), "秒")
