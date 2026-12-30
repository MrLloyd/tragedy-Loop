"""根目录运行。只输出路径名和验收计数。"""
from copy import deepcopy
from dataclasses import replace
from pathlib import Path
import sys
import runpy
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from author_view import check as base
from decision.visibility import SEATS, H, Input
from decision.visibility.planning import PlanningSession


def denied(session, ticket, seat):
    assert session.inputs(ticket, seat) is None
    assert session.deliver(ticket, seat) is None


def lifecycle(q, handle, later):
    fault = None

    def query(op, h, **kw):
        if op == fault:
            raise TimeoutError
        value = q(op, h, **kw)
        if fault == "混合" and op == "domain":
            return dict(value, group=["J", "0"])
        if fault == "逆序" and op == "state":
            next(m for e in value["log"] for m in e["messages"]
                 if len(m["audience"]) == 4)["audience"].reverse()
        return value

    s = PlanningSession(query)
    other = PlanningSession(q)
    a = s.refresh(handle)
    b = other.refresh(handle)
    assert a == b and a is not b
    t = s.select(a, "0")
    assert t and s.inputs(t, "0") == other.inputs(other.select(b, "0"), "0")
    denied(other, t, "0")
    review = s.review(handle)
    assert s.inputs(t, "0") and review == a
    for bad in (review, b, replace(a), None, object()):
        assert s.select(bad, "0") is None
        denied(s, t, "0")
        t = s.select(a, "0")
    for bad in ("J", "1", "9", 0, None, []):
        assert s.select(a, bad) is None
        denied(s, t, "0")
        t = s.select(a, "0")
    replacement = s.select(a, "0")
    assert replacement and replacement is not t
    denied(s, t, "0")
    t = replacement
    s.refresh(later)
    denied(s, t, "0")
    back = s.refresh(handle)
    assert back == a and back.payloads[0] is a.payloads[0]
    assert s.select(a, "0") is None
    fresh = s.select(back, "0")
    assert fresh and fresh is not t
    denied(s, t, "0")
    s.close()
    denied(s, fresh, "0")
    assert s.select(back, "0") is None
    for problem in ("混合", "逆序", "observe", "state", "domain"):
        a = s.refresh(handle)
        t = s.select(a, "0")
        assert t
        fault = problem
        if problem == "混合":
            failed = s.refresh(handle)
            assert all(s.select(failed, seat) is None for seat in SEATS)
        else:
            try:
                s.refresh(handle)
            except (ValueError if problem == "逆序" else TimeoutError):
                pass
            else:
                raise AssertionError(problem)
        denied(s, t, "0")
        assert s.select(a, "0") is None
        fault = None


def check(engine):
    def q(op, h, **kw):
        return engine.call(op, id=h, **kw)

    cuts = {
        "丁": [2,13], "乙": [0,2,12,13,14,15,16,17,56,66,67],
        "乙竖": [14,15,17], "乙换角": [12,13,14,15,67],
        "开议": [12,13,14], "手下": [2,3,57,58],
        "代行1": [40,44], "代行2": [40,44],
        "癸对": [3,97,98], "换位": [3,97,98], "癸转": [97,98,99],
    }
    extra = runpy.run_path(str(base.AUDIT / "coverage/check.py"))["cases"]
    cases = {k:deepcopy((c,m,w)) for k,c,m,w in (*base.r.fixtures(), *extra()) if k in cuts}
    c,m,w = cases["乙"]
    cases["开议"] = dict(c,talk=1),m,w
    for source in ("乙", "乙换角"):
        c,m,w = deepcopy(cases[source])
        c["calendar"][0]["actor"] = "男学生"
        m[3]["pick"]["arg"]["play"]["targets"][0] = "男学生"
        m[4] = base.play("0", ["不安+1"], ["男学生"])
        cases[source+"揭示"] = c,m,w
        cuts[source+"揭示"] = [13,58,59,73]
    c,m,_ = deepcopy(cases["癸对"])
    m[1]["draw"]["order"] = "CAB"
    m[-1]["pick"]["group"] = ["0"]
    cases["换位"] = c,m,["0"]
    results = {}
    for name, points in cuts.items():
        c,m,w = cases[name]
        h = q("initialize", 0, config=c)["id"]
        run = q("expand", h, labels=m)
        assert q("outcome", run["result"]["id"]) == w
        if name == "丁":
            points.extend(i for i,label in enumerate(run["labels"]) if isinstance(label,dict)
                          and "answer" in label.get("pick",{}).get("arg",{}))
        session = PlanningSession(q)
        handles = {}
        ticket = seat = None
        for n,label in enumerate([*run["labels"], None]):
            if n in points or label is None:
                handles[n] = h
                a = session.refresh(h)
                denied(session, ticket, seat)
                now = q("state", h)["now"]
                faces = dict(now["board"]["roles"])
                assert engine.project(now, list(faces))["characters"].keys() == faces.keys()
                batch = None
                recipients = []
                for current in SEATS:
                    old, previous = ticket, seat
                    ticket, seat = session.select(a, current), current
                    denied(session, old, previous)
                    if not ticket:
                        denied(session, ticket, seat)
                        continue
                    recipients.append(seat)
                    data = session.inputs(ticket, seat)
                    assert type(data) is tuple and all(type(v) is bytes for v in data)
                    assert batch is None or data is batch
                    batch = data
                    task = a.inputs[0].task
                    slots = task.slots or ("匿名",)
                    view = a.record.author if seat == "J" else a.record.public
                    assert data == tuple(Input(slot, view, task).encode() for slot in slots)
                    assert session.deliver(ticket, seat) == (task.kind, slots)
                    for wrong in (*SEATS, None, 1):
                        if wrong != seat:
                            denied(session, ticket, wrong)
                if label is None:
                    assert not recipients
                results[name,n] = (tuple(recipients), batch, a.record.public,
                                   q("domain",h).get("group"))
            if label is not None:
                h = q("step", h, label=label)["id"]
        if name == "乙":
            lifecycle(q, handles[13], handles[14])
        session.close()
        denied(session, ticket, seat)
        print(name, len(handles), flush=True)

    def at(k,n):
        return results[k,n][:2]

    empty = ((), None)
    assert len(cuts["丁"]) > 2
    assert [at("丁",n)[0] for n in cuts["丁"][:3]] == [H, ("0",), H]
    assert all(at("丁",n) == empty for n in cuts["丁"][3:])
    assert [at("乙",n)[0] for n in cuts["乙"]] == [
        H,H,("J",),("0",),("1",),("2",),(),(),(),("J",),("1",)]
    assert [at("开议",n)[0] for n in cuts["开议"]] == [("J",),H,H]
    assert at("乙",12) != at("乙换角",12)
    assert at("乙揭示",13) == at("乙换角揭示",13)
    assert results["乙揭示",58][2] == results["乙换角揭示",58][2]
    assert results["乙揭示",59][2] != results["乙换角揭示",59][2]
    assert at("乙揭示",73)[1] and at("乙换角揭示",73)[1]
    assert at("乙揭示",73)[1] != at("乙换角揭示",73)[1]
    for n in (13,14,15,67):
        assert at("乙",n) == at("乙换角",n)
    for n in (14,15):
        assert at("乙",n) == at("乙竖",n)
    assert results["乙",17][2] != results["乙竖",17][2]
    assert at("手下",2) == empty and at("手下",3)[0] == H
    for x,y in [(("手下",57),("手下",58)), (("代行1",44),("代行2",44)),
                (("代行1",40),("代行1",44)), (("代行2",40),("代行2",44))]:
        assert results[x][2] == results[y][2] and results[x][3] != results[y][3]
        assert at(*x) == at(*y) == empty
    assert at("癸对",3) == at("换位",3) == at("癸转",98) == empty
    assert at("癸对",97)[1] == at("换位",97)[1] == at("癸转",97)[1]
    assert at("癸对",97)[0] == at("癸转",97)[0] == ("1",)
    assert at("换位",97)[0] == ("0",) and at("癸转",99)[0] == ("0","2")
    print("通过", len(results), "切点，含终局")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("须开启断言")
    base.prepare()
    engine = base.Engine()
    try:
        with patch("decision.visibility.hash", return_value=0, create=True):
            check(engine)
    finally:
        engine.close()
