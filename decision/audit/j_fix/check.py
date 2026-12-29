"""针对复审的三个反例。使用真实进程，只在本次测试的调用边界注入故障。"""
from pathlib import Path
import sys
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "j_cross"))
from probes import private, fixture, denied, stopped, leaders, lifecycle, cache


def mixed():
    config, moves = fixture()
    with private(config) as host:
        host.advance(moves[0])
        low = host._session
        for seat in ("0", "1", "2", "J", "", None):
            t = host.select("J")
            assert t and host.inputs(t, "J")
            denied(low, t)
            assert low.select(low._current, seat) is None
            denied(host, t)
            assert host.select("J")
            denied(host, t)
        print("六次低层选席均使私票失效，重领不复活")


def corrupted(duplicate):
    config, moves = fixture()
    with private(config) as host:
        if duplicate:
            host.advance(moves[0])
            assert host.select("J")
        buckets = host._private_cache.buckets
        original = host._engine.call
        changed = []

        def alter(op, **kw):
            result = original(op, **kw)
            if op in ("step", "expand", "state"):
                edges = result["log"] if op == "state" else [
                    result["entry"] if op == "step" else result["result"]["entry"]]
                for e in edges:
                    messages = e["messages"]
                    if duplicate:
                        for i, m in enumerate(messages):
                            if m["kind"] == "初区":
                                messages.insert(i, m)
                                changed.append(op)
                                break
                    elif e["label"] == "auto":
                        messages.append(dict(kind="选择", args=["伪报"], audience=["J"]))
                        changed.append(op)
            if op == "observe" and kw["seat"]=="J":
                column = result["messages"]
                if duplicate:
                    for i, item in enumerate(column):
                        if item[0]=="初区":
                            column.insert(i,item)
                            break
                else:
                    column.append(["选择", ["伪报"]])
            return result

        with patch.object(host._engine, "call", alter):
            stopped(host, lambda: host.advance(moves[int(duplicate)]))
        assert "step" in changed and host._private_cache.buckets is buckets
        print("重复初区" if duplicate else "自动步伪报", "接纳前拒绝，私桶保持")


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("需开启断言")
    mixed()
    corrupted(False)
    corrupted(True)
    leaders()
    lifecycle()
    cache()
