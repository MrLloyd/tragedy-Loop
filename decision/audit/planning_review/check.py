"""只打印汇总和故障位置。逐局使用同版正式程序，禁止 -O。"""
from collections import Counter
from copy import deepcopy
from itertools import permutations
from pathlib import Path
import hashlib
import json
import runpy
import sys
from types import FunctionType
from unittest.mock import patch

from oracle import H, S, VERSION, empty, expected, lifetime, records, window, wire

AUDIT = Path(__file__).resolve().parents[1]
ROOT = AUDIT.parents[1]
sys.path[:0] = [str(ROOT), str(AUDIT)]
import replay
from special.check import baseline
from preview.native import Engine, EXE
from decision.visibility.planning import PlanningSession

counts = Counter()
classes = {}
trace = {}
position = "基线"


def consistent(category, key, value):
    bucket = classes.setdefault(category, {})
    assert bucket.setdefault(key, value) == value


def paths():
    yield from replay.fixtures()
    yield from runpy.run_path(str(AUDIT / "coverage/check.py"))["cases"]()
    for name in "庚辛壬":
        init, run = map(json.loads, (AUDIT / "special" / (name + ".jsonl")).read_bytes().splitlines())
        yield name, init["config"], [x for x in run["labels"] if x != "auto"], {
            "庚": ["J"], "辛": list(H), "壬": ["0"]}[name]
    for name, c, moves, win in deepcopy(list(replay.fixtures())):
        if name == "乙":
            yield "开议", dict(c, talk=1), deepcopy(moves), win
        if name in ("乙", "乙换角"):
            c["calendar"][0]["actor"] = "男学生"
            moves[3]["pick"]["arg"]["play"]["targets"][0] = "男学生"
            moves[4]["pick"]["arg"]["play"] = dict(cards=[["不安+1", 1]], targets=["男学生"])
            yield name+"揭示", c, moves, win
        if name == "癸对":
            for i, order in enumerate(permutations("ABC")):
                m = deepcopy(moves)
                m[1]["draw"]["order"] = "".join(order)
                group = [str(order.index("C"))]
                m[-1]["pick"]["group"] = group
                yield "排列" + str(i), c, m, group


def opponent(rows):
    return rows[0], rows[1]


simulate = FunctionType(opponent.__code__, {"__builtins__": {}})


def probe(batch, authorized):
    # 外层先逐字节验权。内层只接收假设对手的两项，不交外层 J 记录。
    if type(batch) is not tuple or not all(type(b) is bytes for b in batch) or batch != authorized:
        raise PermissionError
    return batch, tuple(simulate(("假设公开", branch)) for branch in ("甲", "乙"))


def inspect_frame(session, frame, views, menu, task, old):
    recipients, operators, wanted = expected(task, views, menu)
    assert frame.payloads == wanted
    for key, actual in (("*", frame.record.public), ("J", frame.record.author)):
        assert wire(dict(initial=json.loads(actual.initial), messages=actual.messages,
                         groups=actual.groups, actions=[(i, json.loads(b)) for i,b in actual.actions])) == wire(views[key])
    for t, s in old:
        empty(session, t, s)
    result = {}
    batch = None
    for s in S:
        t = session.select(frame, s)
        assert (t is not None) == (s in recipients)
        assert session.permits(frame, s) == (s in operators)
        assert session.notice(frame, s) == (task[0] if s in recipients else None)
        for previous, owner in old[-4:]:
            empty(session, previous, owner)
        receipt = session.deliver(t, s)
        if t is None:
            empty(session, t, s)
        else:
            old.append((t, s))
            data = session.inputs(t, s)
            assert data == wanted and (batch is None or batch is data)
            batch = data
            assert type(receipt) is tuple and type(receipt[1]) is tuple
            assert all(type(v) is str for v in (receipt[0], *receipt[1]))
            assert receipt == (task[0], task[1] or ("匿名",))
            assert probe(data, wanted)[1] == (("假设公开","甲"), ("假设公开","乙"))
            for invalid in (receipt, (bytearray(data[0]),), data + (b"extra",)):
                try:
                    probe(invalid, wanted)
                except PermissionError:
                    continue
                raise AssertionError
            for bad in (*S, None, 0, [], "匿名"):
                if bad != s:
                    empty(session, t, bad)
            shadow = json.loads(data[0])
            shadow["messages"].append("外部意图")
            assert session.inputs(t, s) == wanted
            counts["个人回执"] += 1
        result[s] = receipt
        consistent("本人", (s, wire(views["*"]), wire(views[s])), (receipt, s in operators))
    public = wire(views["*"])
    consistent("公开", public, (task, None if "J" in recipients else batch))
    if "J" in recipients:
        consistent("剧作家", (public, wire(views["J"])), probe(batch, wanted))
    return batch, result


def run(engine, name, config, moves, win):
    global position
    position = name, "初始化"

    def q(op, h, **kw):
        return engine.call(op, id=h, **kw)

    start = engine.call("initialize", config=config)["id"]
    full = q("expand", start, labels=moves)
    end = full["result"]["id"]
    assert q("outcome", end) == win
    session = PlanningSession(q)
    if name in ("乙", "乙竖", "乙揭示", "乙换角揭示", "癸转"):
        points = (97,98,99) if name == "癸转" else ((58,59) if name.endswith("揭示") else (16,17))
        for cut in points:
            raw = q("replay", start, labels=full["labels"][:cut])["id"]
            v = records(q, raw, q("state", raw)["log"])
            consistent("截点", (name, cut), wire(v["*"]))
            if q("domain", raw)["mode"] == "自动":
                internal = session.refresh(raw)
                for s in S:
                    assert session.select(internal, s) is None and not session.notice(internal, s)
                    empty(session, None, s)
                counts["内部自动"] += 1
        session.close()
    old, history = [], []
    h = start
    answered = False
    for i, move in enumerate([*moves, None]):
        position = name, i
        state = q("state", h)
        now, log = state["now"], state["log"]
        n = len(log)
        position = name, i, n
        assert [e["label"] for e in log] == full["labels"][:n]
        faces = dict(now["board"]["roles"])
        status = engine.project(now, list(faces))["characters"]
        assert status.keys() == faces.keys()
        if name in ("乙","乙换角") and n == 13:
            consistent("角色", name, wire(status))
        views = records(q, h, log)
        assert views["J"]["initial"]["secret"]["roster"] == config["roster"]
        for s in S:
            assert q("observe", end, seat=s, length=n)["messages"] == views[s]["messages"]
        menu = q("domain", h)
        task = window(views["*"])
        pc = now["pc"] if menu["mode"] == "选" else None
        kind = {"首队长":"首队长", "后手放置":"剧作家放置", "整组推理":"匿名独答",
                "放置0":"主人公放置", "放置1":"主人公放置", "放置2":"主人公放置"}.get(pc)
        if pc == "商议" and now["loop"] == 1:
            kind = "轮初商议"
        if pc == "答题" and not answered:
            kind = "首题商议"
            answered = True
        assert menu["mode"] != "自动" and (task and task[0]) == kind
        if move is None:
            assert menu["mode"] == "终局" and not menu["labels"] and not task
            assert q("outcome", h) == win and n == len(full["labels"])
        frame = session.refresh(h)
        batch, results = inspect_frame(session, frame, views, menu, task, old)
        if task and not counts[kind]:
            lifetime(PlanningSession, q, h, next(s for s in S if results[s]))
        counts[kind or "关闭"] += 1
        history.append((h, frame, batch, results))
        trace[name,n] = ({s:wire(v) for s,v in views.items()}, batch, results, menu["group"])
        if move is not None:
            h = q("expand", h, labels=[move])["result"]["id"]
    # 从终点回看，再撤回重刷。保存的值相同，原对象和旧票不复活。
    if name in ("乙", "癸转", "开议", "乙揭示", "乙换角揭示"):
        for handle, prior, data, replies in reversed(history):
            review = session.review(handle)
            assert review == prior and review is not prior
            back = session.refresh(handle)
            for stale in (prior, review):
                for s in S:
                    assert session.select(stale, s) is None
            for s in S:
                ticket = session.select(back, s)
                assert session.deliver(ticket, s) == replies[s]
                assert session.inputs(ticket, s) == (data if replies[s] else None)
                if ticket:
                    old.append((ticket,s))
            for ticket, s in old[:-1]:
                empty(session, ticket, s)
            counts["回看重刷"] += 1
    session.close()
    for ticket, s in old:
        empty(session, ticket, s)
    counts["路径"] += 1


def compare():
    assert classes["角色"]["乙"] != classes["角色"]["乙换角"]
    for a,b,n in (("乙","乙竖",16), ("乙揭示","乙换角揭示",58)):
        cuts = classes["截点"]
        assert cuts[a,n] == cuts[b,n] and cuts[a,n+1] != cuts[b,n+1]
    for n in (13,73):
        x,y = (trace[k,n][1] for k in ("乙揭示","乙换角揭示"))
        assert x and y and (x == y) == (n == 13)
    assert counts["内部自动"] and counts["匿名独答"] >= 6
    for left, right in [(("手下",57), ("手下",58)), (("代行1",40), ("代行1",44)),
                        (("代行1",44), ("代行2",44))]:
        a,b = trace[left],trace[right]
        assert all(a[0][s] == b[0][s] for s in (*H,"*"))
        assert a[3] != b[3] and a[1] is b[1] is None
    for n in (14,15):
        a,b = trace["乙",n],trace["乙竖",n]
        assert a[0]["0"] != b[0]["0"] and a[0]["*"] == b[0]["*"]
        assert a[1] == b[1] and len(a[1]) == 1 and a[2] == b[2]
        assert len(trace["开议",n][1]) == 3
    assert trace["乙",12][1] != trace["乙换角",12][1]
    for n in (13,14,15,67):
        assert trace["乙",n][1] == trace["乙换角",n][1] is not None
    solo = [trace["排列"+str(i),97] for i in range(6)]
    assert len({r[1] for r in solo}) == 1 and solo[0][1]
    assert Counter(s for r in solo for s in H if r[2][s]) == Counter(dict.fromkeys(H,2))
    assert len(trace["癸转",99][1]) == 2
    assert trace["癸转",99][2] == {s:(("首题商议", ("0","2")) if s in "02" else None) for s in S}


def main():
    global position
    baseline()
    for path, digest in [(EXE, VERSION),
                         (EXE.with_name("status.exe"), "cd1001dfcf822dfe876325c07f08fc269bc36200f7c28eea8c38a167313ad6c9"),
                         (ROOT/"preview/status.lean", "5edd4abec171b53669dd212d56edddf3b60636a02ce8173593f114de0a42ef79")]:
        with path.open("rb") as f:
            assert hashlib.file_digest(f, "sha256").hexdigest() == digest
    e = Engine()
    try:
        with patch("decision.visibility.hash", return_value=0, create=True):
            for case in paths():
                run(e, *case)
                if counts["路径"] % 10 == 0:
                    print("完成路径", counts["路径"], flush=True)
        position = "成对检查"
        compare()
    finally:
        e.close()
    print("通过", dict(counts))
    print("同观类", {k:len(classes[k]) for k in ("公开","本人","剧作家")})


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("请开启断言")
    try:
        main()
    except Exception as error:
        tb = error.__traceback__
        while tb:
            print(Path(tb.tb_frame.f_code.co_filename).name, tb.tb_lineno)
            tb = tb.tb_next
        raise SystemExit(f"失败 {position} {type(error).__name__}") from None

