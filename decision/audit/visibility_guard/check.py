"""用正式切点验当前出口。注入只改内存副本，不作可达性证据。"""
from copy import deepcopy
from collections import Counter
from itertools import permutations
from pathlib import Path
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "visibility_review"))
import check as c
from decision.visibility import Session, SEATS
from visibility.check import cases


def verify(session, snapshot, kind=None, notified=(), actor=None):
    for seat in (*SEATS, "匿名", "3", "", None, 0, ["0"]):
        hint = session.notice(snapshot, seat)
        assert hint == (kind if seat in notified else None)
        assert session.permits(snapshot, seat) is (actor is not None and seat == actor)


def inject(handle):
    # 固定同一套正式响应，逐项只改一个字段。
    original = {(op, seat): c.query(op, handle, **({"seat": seat} if seat else {}))
                for op, seat in [("observe", "0"), ("observe", "J"),
                                 ("state", None), ("domain", None)]}
    def q(op, h, **kw):
        assert h == handle
        if op == stop:
            raise TimeoutError
        return data[op, kw.get("seat")]

    stop = None
    data = original
    session = Session(q)
    def reset():
        nonlocal data, stop
        stop = None
        data = deepcopy(original)
        snapshot = session.refresh(handle)
        verify(session, snapshot, "主人公放置", ("0",), "0")
        return snapshot

    def reject(old, error=ValueError):
        try:
            session.refresh(handle)
        except error:
            verify(session, old)
            verify(session, None)
        else:
            raise AssertionError("故障刷新应拒绝")

    bad = [None, {}, "J012", ("J",), [], ["J", "J"], ["3"], [0], [None],
           [["0"]], ["J", "0", "1", "2", "2"]]
    bad.extend(list(p) for p in permutations(SEATS) if p != SEATS)
    edits = [dict(audience=a) for a in bad]
    edits += [dict(args=a) for a in ("", {}, None, (), [1], [[]])]
    edits += [dict(kind=None), dict(kind=""), dict(extra=[])]
    for edit in edits:
        old = reset()
        msg = next(m for e in data["state", None]["log"] for m in e["messages"]
                   if m["audience"] == list(SEATS))
        msg.update(edit)
        reject(old)
    for key in ("audience", "kind", "args"):
        old = reset()
        del data["state", None]["log"][0]["messages"][0][key]
        reject(old)
    for value in (None, {}, "消息", [None], [[]]):
        old = reset()
        data["state", None]["log"][-1]["messages"] = value
        reject(old)
    old = reset()
    data["state", None]["log"][0]["messages"][0]["audience"].reverse()
    try:
        session.review(handle)
    except ValueError:
        verify(session, old, "主人公放置", ("0",), "0")
    else:
        raise AssertionError("回看漏收")
    reject(old)
    for op in ("observe", "state", "domain"):
        old = reset()
        stop = op
        reject(old, TimeoutError)
    for field, val in (("group", "0"), ("discussion", "")):
        old = reset()
        data["domain", None][field] = val
        reject(old)
    old = reset()
    data["domain", None]["group"] = ["1"]
    verify(session, session.refresh(handle))
    verify(session, old)

    # 每个非空真子集的每种排列，重复同一行两次，独立构造 J 回查。
    clean = reset()
    for size in (1, 2, 3):
        for p in permutations(SEATS, size):
            data = deepcopy(original)
            row = dict(kind="选择", args=["甲", "甲"], audience=list(p))
            data["state", None]["log"][-1]["messages"].extend([row, row])
            if "J" in p:
                data["observe", "J"]["messages"].extend([["选择", row["args"]]] * 2)
            a = session.refresh(handle)
            assert a.record.public == clean.record.public
            before = clean.record.author
            extra = (("选择", ("甲", "甲")),) * 2 if "J" in p else ()
            assert a.record.author.messages == before.messages + extra
            assert a.record.author.groups == before.groups + (((2,),) if extra else ())
            verify(session, a, "主人公放置", ("0",), "0")
            verify(session, clean)
    print("全席其余 23 排列、40 种真子集序列、畸形发布与刷新故障通过")


def run(name):
    config, moves, win = cases[name]
    start = c.query("initialize", config=config)["id"]
    expanded = c.query("expand", start, labels=moves)
    end = expanded["result"]["id"]
    assert c.query("outcome", end) == win
    session = Session(c.query)

    def at(n):
        return c.query("replay", start, labels=expanded["labels"][:n])["id"]

    verify(session, None)
    first = session.refresh(start)
    verify(session, first, "首队长", ("0", "1", "2"))
    if name == "乙":
        j = session.refresh(at(12))
        verify(session, j, "剧作家放置", ("J",), "J")
        h = at(13)
        live = session.refresh(h)
        verify(session, j)
        other = Session(c.query)
        for stale in (other.refresh(h), session.review(h), session.review(start), deepcopy(live)):
            verify(session, stale)
        verify(other, live)
        verify(session, live, "主人公放置", ("0",), "0")
        newer = session.refresh(h)
        verify(session, live)
        verify(session, newer, "主人公放置", ("0",), "0")
        verify(session, session.refresh(at(16)))
        verify(session, newer)
        inject(h)
    elif name == "癸转":
        solo = session.refresh(at(97))
        verify(session, solo, "匿名独答", ("1",), "1")
        verify(session, session.refresh(at(98)))
        verify(session, solo)
        verify(session, session.refresh(at(99)), "首题商议", ("0", "2"))
    else:
        for n in ((57, 58) if name == "手下" else (44,)):
            h = at(n)
            group = c.query("domain", h)["group"]
            assert group == ({57: ["J"], 58: ["0", "1", "2"]}[n] if name == "手下" else [name[-1]])
            verify(session, session.refresh(h))
    verify(session, first)
    verify(session, session.refresh(end))
    print(name, "当前提示及个人许可通过")
    return Counter(tuple(m["audience"]) for e in c.query("state", end)["log"]
                   for m in e["messages"])


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("须开启断言")
    c.baseline()
    audiences = Counter()
    with subprocess.Popen([c.r.exe], stdin=-1, stdout=-1, encoding="utf8") as c.proc:
        for name in ("乙", "癸转", "手下", "代行1", "代行2"):
            audiences.update(run(name))
    print("五局实收受众", dict(audiences))
