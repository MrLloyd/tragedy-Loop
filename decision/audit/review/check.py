"""仅限离线复审。用正式抽取和合法答题展示控制席泄露。"""
import json
import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import replay
from special.check import baseline


def witness(order):
    _, config, moves, _ = next(c for c in replay.fixtures() if c[0] == "癸对")
    moves[1]["draw"]["order"] = order
    actor = str(order.index("C"))
    moves[-1]["pick"]["group"] = [actor]
    with subprocess.Popen([replay.exe], stdin=-1, stdout=-1, encoding="utf8") as proc:
        def query(op, handle=0, **args):
            print(json.dumps(dict(op=op, id=handle, **args)), file=proc.stdin, flush=True)
            return json.loads(proc.stdout.readline())["ok"]

        start = query("initialize", config=config)["id"]
        run = query("expand", start, labels=moves)
        assert len(run["labels"]) == 98 and run["labels"][-1] == moves[-1]
        end = run["result"]["id"]
        cut = query("replay", start, labels=run["labels"][:-1])["id"]
        views = {}
        for seat in replay.seats:
            views[seat] = query("observe", cut, seat=seat)
            assert views[seat] == query("observe", end, seat=seat, length=97)
            letters = [a for k, a in views[seat]["messages"] if k == "字母"]
            assert letters == ([] if seat == "J" else [[order[int(seat)]]])
        public = [(m["kind"], m["args"]) for edge in query("state", cut)["log"]
                  for m in edge["messages"] if set(m["audience"]) == set(replay.seats)]
        assert not any(k in ("资格", "C推理", "整组判定") for k, _ in public)
        menu = query("domain", cut)
        assert menu["group"] == [actor] and menu["discussion"] == []
        assert query("outcome", end) == [actor]
        assert ["C推理", [actor, "医生"]] in query("observe", end, seat="J")["messages"]
        print(order, "独答及独胜", actor)
        return views, public


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("请启用断言")
    baseline()
    a, p = witness("ACB")
    b, q = witness("CAB")
    assert p == q
    for seat in replay.seats:
        assert (a[seat] == b[seat]) == (seat in ("J", "2"))
    print("独答前公开列、J 与 2 的完整观察相同，控制席不同")
