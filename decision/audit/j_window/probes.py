"""独立检查制作、同源故障和缓存边界。"""
from collections import Counter
from check import Engine, VerifiedHost, closing, deepcopy, json, paths, replay, area, trace
from unittest.mock import patch
from decision.visibility import Input


def days():
    sample = deepcopy(replay.cases[19])
    c, moves = sample["config"], sample["inputs"]
    c["loops"] = 2
    c["roster"].append(dict(name="手下", origin=None, sources=[],
                            role=dict(front="平民", back=None)))
    for i in (2, 9):
        moves[i]["pick"]["arg"]["play"]["targets"] = ["医院", "都市", "神社"]
    moves.insert(1, area("神社"))
    moves.append(area("医院"))
    stats = Counter()
    trace(c, moves, stats, {}, set())
    assert stats["入窗日2"] == 1 and stats["正"] == 2
    print("跨日", dict(stats))


def wire():
    fs, ll = (deepcopy(replay.cases[i]["config"]) for i in (0, 16))
    missing = deepcopy(fs)
    del missing["roster"][0]["role"]["back"]
    with closing(Engine()) as engine:
        for bad in (dict(ll, d=None), dict(fs, d=None), dict(fs, talk=0.0), missing):
            try:
                engine.call("initialize", config=bad)
            except ValueError:
                continue
            raise AssertionError("意外接受制作")
    for c in (ll, fs):
        explicit = dict(c, extra=dict(c["extra"], y2=None, territory=None, added=None))
        with closing(VerifiedHost(c)) as a, closing(VerifiedHost(explicit)) as b:
            assert a._initial == b._initial and a._config == b._config
            assert json.loads(a._initial_now)["dProvided"] == ("d" in c)


def shared():
    # 单一目录同时影响两个查询，能通过一致性检查。
    call = Engine.call

    def damaged(e, op, **kw):
        value = call(e, op, **kw)
        if op in ("observeGrouped", "observe"):
            view = value["views"][0] if op == "observeGrouped" else value
            assert view["initial"]["rules"].pop()
        return value

    c = replay.cases[0]["config"]
    with patch.object(Engine, "call", damaged), closing(VerifiedHost(c)) as host:
        t = host.select("0")
        batch = host.inputs(t, "0")
        original = call(host._engine, "observe", id=host._frames[0].handle, seat="0")
        assert len(batch) == 3
        assert all(json.loads(x)["initial"]["rules"] == original["initial"]["rules"][:-1]
                   for x in batch)


def lifecycle():
    c, moves = next((c, m) for name, c, m in paths() if name == "基础111")
    with closing(VerifiedHost(c)) as host:
        host.advance(moves[0])
        assert host.select("J") is None
        host.advance(moves[1])
        ticket = host.select("1")
        assert ticket
        prior = host._session._cache.buckets
        host.review()
        assert host._session._cache.buckets is prior and host.deliver(ticket, "1")
        host.undo()
        assert not host.inputs(ticket, "1") and not host.select("J")
        host.advance(moves[1])
        assert host.select("1") and not host.deliver(ticket, "1")
        for move in moves[2:13]:
            host.advance(move)
            if len(host._frames[-1].entries) in (57, 58):
                assert all(host.select(s) is None for s in "J012")
        assert len(host._frames[-1].entries) == 58

    with closing(VerifiedHost(c)) as host:
        host.advance(moves[0])
        cache = host._session._cache
        previous = deepcopy(cache.buckets)
        encode = Input.encode
        slots = []

        def interrupted(x):
            slots.append(x.scope)
            if len(slots) == 3:
                raise InterruptedError
            return encode(x)

        with patch.object(Input, "encode", interrupted):
            try:
                host.advance(moves[1])
            except InterruptedError:
                assert slots == list("012") and cache.buckets == previous
                assert not host._frames and host._session._ticket is None
                assert host._session._current is None and host._process.poll() is not None
            else:
                raise AssertionError("未触发第三槽中断")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("须开启断言")
    days()
    wire()
    shared()
    lifecycle()
    print("制作正反、共同删目录复现、回看撤回、第三槽中断通过")
