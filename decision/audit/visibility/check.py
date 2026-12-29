"""在根目录执行。所有真局字段均留在可信验收进程。"""
import json
from pathlib import Path
import runpy
import subprocess
import sys
from unittest.mock import patch

AUDIT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(AUDIT.parents[1]), str(AUDIT)]
import replay as r
from special.check import baseline
from decision.visibility import Session, SEATS, H

extra = runpy.run_path(str(AUDIT / "coverage/check.py"))["cases"]
cases = {name: (c, moves, winners) for name, c, moves, winners in (*r.fixtures(), *extra())}


def notices(a):
    return tuple(a.notice(s) for s in SEATS)


def check(q, name, cuts, session=None, variant=None):
    if name == "辛":
        init, data = map(json.loads, (AUDIT / "special/辛.jsonl").read_bytes().splitlines())
        config, labels, winners = init["config"], data["labels"], r.H
        start = q("initialize", config=config)["id"]
        end = q("replay", start, labels=labels)["id"]
    else:
        config, moves, winners = variant or cases[name]
        start = q("initialize", config=config)["id"]
        run = q("expand", start, labels=moves)
        labels, end = run["labels"], run["result"]["id"]
    assert q("outcome", end) == winners
    session = session or Session(q)
    samples = {}
    for n in sorted(set(cuts) | {len(labels)}):
        handle = q("replay", start, labels=labels[:n])["id"]
        a = session.refresh(handle)
        samples[n] = a
        j = q("observe", end, seat="J", length=n)
        assert json.loads(a.record.author.initial)["secret"]["roster"] == config["roster"]
        assert a.record.author.messages == tuple((k, tuple(v)) for k, v in j["messages"])
        assert json.loads(a.record.public.initial) == q("observe", end, seat="0", length=n)["initial"]
        assert not a.record.public.actions and not a.record.public.groups
        assert a.payloads == tuple(x.encode() for x in a.inputs)
        for x in a.inputs:
            assert x.view == (a.record.author if x.scope == "J" else a.record.public)
        if n == len(labels):
            assert not a.inputs and not any(notices(a)) and a.status == "等待"
        if n == 2 and name == "乙":
            assert all(not session.permits(a, seat) for seat in SEATS)
        if n == 13 and name == "乙开议":
            assert [session.permits(a, seat) for seat in SEATS] == [False, True, False, False]
        if n == 13 and name == "乙":
            assert session.permits(a, "0") and not session.permits(a, "1")
            back = session.review(handle)
            assert not session.permits(back, "0") and session.permits(a, "0")
            assert back.inputs == a.inputs
            assert session.refresh(handle).inputs == a.inputs and not session.permits(a, "0")
    print(name, "通过", len(samples), flush=True)
    return samples, start, labels, end


def fs(q):
    session = Session(q)
    a, start, labels, end = check(q, "乙", [0, 2, 4, 5, 8, 12, 13, 14, 15, 16, 17, 20, 56, 66, 67], session)
    assert not a[56].inputs
    assert a[4].record == a[5].record and a[8].status == "未证"
    assert a[2].window == a[56].window == H and not a[13].window
    assert notices(a[2]) == (None,) + ("轮初商议",)*3
    assert a[56].status == "未证" and not any(notices(a[56]))
    assert [x.scope for x in a[2].inputs] == list(H)
    assert a[12].inputs[0].scope == "J" and a[12].record.author.groups == ((1,),)
    assert a[56].record.author.actions[:2] == a[13].record.author.actions
    assert json.loads(a[13].record.author.actions[-1][1]) == labels[12]["pick"]["arg"]
    assert ("轮末失败依据", ("FS.R2",)) in a[66].record.author.messages
    assert sum(k == "手牌" for k, _ in a[66].record.author.messages) == 2
    for n, s in [(13, "0"), (14, "1"), (15, "2"), (67, "1")]:
        x, = a[n].inputs
        assert x.scope == s and x.task.slots == (s,) and notices(a[n]).count("主人公放置") == 1
    assert a[16].status == "等待" and a[17].status == "等待"
    b, _, _, other = check(q, "乙竖", [14, 16, 17, 20], session)
    for n in (14, 16):
        assert q("observe", end, seat="0", length=n) != q("observe", other, seat="0", length=n)
        assert a[n].record == b[n].record and a[n].inputs == b[n].inputs
    assert a[17].record.public != b[17].record.public
    assert a[17].record.author != b[17].record.author
    assert a[20].record.author != b[20].record.author
    for n in (16, 17, 16, 12):
        handle = q("replay", start, labels=labels[:n])["id"]
        warm = session.review(handle)
        cold = Session(q).review(handle)
        assert warm.record == cold.record == a[n].record
        assert warm.inputs == cold.inputs == a[n].inputs
    swapped, *_ = check(q, "乙换角", [12, 13, 67], session)
    assert swapped[12].inputs != a[12].inputs
    for n in (13, 67):
        assert swapped[n].inputs == a[n].inputs
    c, m, w = cases["乙"]
    talk, *_ = check(q, "乙开议", [12, 13], session, (dict(c, talk=1), m, w))
    assert notices(talk[12]) == ("剧作家放置", None, None, None)
    assert talk[13].window == H and tuple(x.scope for x in talk[13].inputs) == H
    assert talk[13].inputs[0].task.actor == "0"
    hand, *_ = check(q, "手下", [57, 58])
    assert hand[57].record.public == hand[58].record.public
    assert not hand[57].inputs and not hand[58].inputs
    assert hand[57].record.author != hand[58].record.author
    assert not hand[57].window and hand[58].window == H
    assert notices(hand[57]) == notices(hand[58]) == (None,)*4
    wm, *_ = check(q, "辛", [62, 75])
    assert not any(notices(wm[62])) and wm[62].status == "未证"
    assert wm[75].inputs[0].view.messages[:len(wm[62].record.author.messages)] == wm[62].record.author.messages


def reveal(q):
    session = Session(q)
    pair = []
    for name, c, moves, winners in list(r.fixtures())[0:3:2]:
        c["calendar"][0]["actor"] = "男学生"
        moves[3]["pick"]["arg"]["play"]["targets"][0] = "男学生"
        moves[4]["pick"]["arg"]["play"] = dict(cards=[["不安+1", 1]], targets=["男学生"])
        a, start, labels, _ = check(q, name+"自杀", [13, 58, 59, 73], session,
                                    (c, moves, winners))
        pair.append(a)
        assert session.review(q("replay", start, labels=labels[:58])["id"]).record == a[58].record
    left, right = pair
    assert left[13].payloads == right[13].payloads
    assert left[58].record.public == right[58].record.public
    assert left[59].record.public.messages[len(left[58].record.public.messages):] == (("失败", ()),)
    assert right[59].record.public.messages[len(right[58].record.public.messages):] == (
        ("同时", ("揭示", "失败")), ("揭示", ("男学生", "亲友")), ("失败", ()))
    assert left[73].payloads != right[73].payloads


def ll(q):
    from copy import deepcopy
    session = Session(q)
    before = None
    for order in ("ACB", "CAB", "BCA", "BAC", "ABC", "CBA"):
        config, moves, _ = deepcopy(cases["癸对"])
        actor = str(order.index("C"))
        moves[1]["draw"]["order"] = order
        moves[-1]["pick"]["group"] = [actor]
        a, start, labels, end = check(q, order, [2, 3, 96, 97], session, (config, moves, [actor]))
        assert a[2].record.public == a[3].record.public and not a[2].inputs
        assert a[2].record.author == a[3].record.author and not a[96].inputs
        single, = a[97].inputs
        assert single.scope == "匿名" and single.task.slots == () and single.task.actor is None
        assert single.view.messages[-1] == ("盘面", ("阶段", "=", "C推理", ";"))
        assert all(k not in ("资格", "字母", "C推理") for k, _ in single.view.messages)
        assert ("C推理", (actor, "医生")) in a[98].record.public.messages
        if before:
            assert before.inputs == a[97].inputs and before.record.author == a[97].record.author
        before = a[97]
        live = q("replay", start, labels=labels[:97])["id"]
        current = session.refresh(live)
        assert current.payloads[0] is a[97].payloads[0]
        for s in SEATS:
            assert session.permits(current, s) == (s == actor)
            assert current.notice(s) == ("匿名独答" if s == actor else None)
        if order == "ACB":
            def altered(op, handle, **kw):
                result = q(op, handle, **kw)
                if op == "domain":
                    result["group"] = ["0"]
                return result
            refused = Session(altered).refresh(live)
            assert refused.payloads == current.payloads and refused.status == "未证"
            assert not any(notices(refused))
            cold = Session(q).review(live)
            assert cold.payloads == current.payloads and cold.payloads[0] is not current.payloads[0]

            def missing(op, handle, **kw):
                result = q(op, handle, **kw)
                if op == "state":
                    result["log"][2]["messages"].pop(1)
                return result

            incomplete = Session(missing).review(live)
            assert incomplete.status == "未证" and not any(notices(incomplete))
            assert incomplete.payloads == current.payloads

            def interrupted(op, handle, **kw):
                if handle == end:
                    raise TimeoutError
                return q(op, handle, **kw)

            isolated = Session(interrupted)
            old = isolated.refresh(live)
            assert isolated.permits(old, actor)
            try:
                isolated.refresh(end)
            except TimeoutError:
                assert not isolated.permits(old, actor)
            else:
                raise AssertionError("未拒绝失效读数")
        session.refresh(end)
        assert not session.permits(current, actor)
    wrong, *_ = check(q, "癸转", [97, 98, 99])
    assert wrong[97].inputs == before.inputs
    assert not wrong[98].inputs and not any(notices(wrong[98]))
    assert wrong[99].window == ("0", "2") and wrong[99].notice("1") is None
    assert not any(k == "资格" for k, _ in wrong[98].record.public.messages)
    for name, n in [("未抑制", 50), ("抑制", 51), ("死卡抑制", 53)]:
        a, *_ = check(q, name, [n-1, n])
        assert a[n].record.letters[2] == (("C",),)
        if name == "未抑制":
            assert a[n].notice("2") == "匿名独答"
        else:
            assert a[n].window == H
            assert all("匿名独答" not in notices(x) for x in a.values())
            assert not any(k == "C推理" for k, _ in a[n].record.public.messages)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("请开启断言")
    baseline()
    with subprocess.Popen([r.exe], stdin=-1, stdout=-1, encoding="utf8") as proc:
        def q(op, id=0, **kw):
            print(json.dumps(dict(op=op, id=id, **kw)), file=proc.stdin, flush=True)
            return json.loads(proc.stdout.readline())["ok"]

        with patch("decision.visibility.hash", return_value=0, create=True):
            fs(q)
            reveal(q)
            ll(q)
    print("正式回放、权限与强制碰撞核对通过")
