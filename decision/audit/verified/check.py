"""从根目录运行。只输出计数和时间。"""
import hashlib
import json
import sys
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from contextlib import closing
from pathlib import Path
from time import perf_counter

sys.path.insert(0, str(Path(__file__).resolve().parents[3]))
from decision.audit.later_guard import check as ref
from decision.visibility.verified import VerifiedHost


def replay(path):
    name, config, moves = path
    counts = Counter(路径=1)
    previous = None
    with closing(VerifiedHost(config)) as host:
        e = host._engine
        cold = ref.PlanningSession.offline(e)
        for move in [None, *moves]:
            if move is not None:
                host.advance(move)
            frame = host._frames[-1]
            h = frame.handle
            state = e.call("state", id=h)
            now = state["now"]
            keys = list(dict(now["board"]["roles"]))
            assert set(e.project(now, keys)["characters"]) == set(keys)
            p, pub, j, groups, actions, key = ref.projection(e, h, state["log"])
            r, stage, _, vote, pending, _ = ref.predict(p, pub, j)
            snapshot = cold.refresh(h)
            assert snapshot == host._session._current
            counts["帧"] += 1
            counts[json.loads(frame.menu)["mode"]] += 1
            later = r > 1 and stage == "商议"
            if later and vote:
                counts["后轮开放"] += 1
            if later and not pending and not vote and p["d"] == 1:
                assert previous == key and now["pc"] == "商议"
                counts["同观异控制对"] += 1
            previous = key if pending and later else None
            for seat in ref.ALL:
                t = host.select(seat)
                u = cold.select(snapshot, seat)
                assert bool(t) == bool(u)
                if pending or (later and not vote):
                    assert t is None
                if vote:
                    assert bool(t) == (seat in ref.H)
                if t is None:
                    counts["拒绝"] += 1
                    continue
                counts["授权"] += 1
                batch = host.inputs(t, seat)
                assert batch == cold.inputs(u, seat)
                assert host.deliver(t, seat) == cold.deliver(u, seat)
                for item in batch:
                    obj = json.loads(item)
                    if seat == "J":
                        assert item == ref.batch("J", j["initial"], j["messages"],
                                                 obj["task"], groups, actions)
                    else:
                        assert item == ref.batch(obj["scope"], p, pub, obj["task"])
        counts["边"] = len(frame.entries)
    return config["m"], counts


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("需要开启断言")
    start = perf_counter()
    for path, digest in [(ref.EXE, ref.VERSION), (ref.EXE.with_name("status.exe"), ref.STATUS)]:
        with path.open("rb") as stream:
            assert hashlib.file_digest(stream, "sha256").hexdigest() == digest
    totals = Counter()
    modules = set()
    with ThreadPoolExecutor(max_workers=4) as pool:
        for module, counts in pool.map(replay, list(ref.paths())):
            modules.add(module)
            totals.update(counts)
            print(module, totals["帧"], flush=True)
    assert len(modules) == 9 and totals["同观异控制对"] == 17
    print(dict(totals), "秒", round(perf_counter()-start, 2))
