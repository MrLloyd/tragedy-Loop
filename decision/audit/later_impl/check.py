"""离线逐停点验收。仅输出计数。"""
from collections import Counter
from copy import deepcopy
import hashlib
import json
from pathlib import Path
import sys
from unittest.mock import patch

audit = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(audit.parents[1]), str(audit)]
from later_review.check import samples, evidence, ALL
from preview.native import Engine, EXE
from decision.visibility import H, SEATS
from decision.visibility.planning import PlanningSession
from special.check import baseline

counts = Counter()
pairs = {}
targets = {}


def check(engine, name, config, moves):
    start = engine.call("initialize", config=config)["id"]
    session = PlanningSession.offline(engine)
    first = engine.call("observe", id=start, seat="0")["initial"]
    h, n, ticket = start, 0, None
    previous = None
    for move in [None, *moves]:
        if move is not None:
            result = engine.call("expand", id=h, labels=[move])
            assert [x for x in result["labels"] if x != "auto"] == [move]
            h = result["result"]["id"]
            n += len(result["labels"])
        state = engine.call("state", id=h)
        assert n == len(state["log"])
        public = [[m["kind"],m["args"]] for edge in state["log"]
                  for m in edge["messages"] if m["audience"] == ALL]
        loop, phase, _, hand, board, vote = evidence(first, public)
        live = session.refresh(h)
        assert session.inputs(ticket, "0") is None
        menu = engine.call("domain", id=h)
        assert menu["mode"] != "自动"
        keys = list(dict(state["now"]["board"]["roles"]))
        assert set(engine.project(state["now"],keys)["characters"]) == set(keys)
        counts["停点"] += 1
        later = loop > 1 and phase == "商议"
        if later or (name.startswith("代行") and n in (40,44)) or state["now"]["pc"] == "手下初区":
            if name in ("手下","代行1","代行2"):
                pairs[name,n] = live.record.public, menu["group"]
            if not vote:
                assert not live.payloads
                for s in SEATS:
                    assert not session.notice(live,s) and session.select(live,s) is None
                if later and first["d"] == 1:
                    assert hand
                    if menu["group"] == ["J"]:
                        previous = live.record.public
                    else:
                        assert previous == live.record.public and menu["group"] == list(H)
                        counts["同观对"] += 1
                        previous = None
                if name == "手下" and n == 58:
                    targets["有"] = h
                continue
            assert menu["group"] == menu["discussion"] == list(H)
            assert len(live.payloads) == 3
            counts["放行"] += 1
            counts["商议开关"+str(first["talk"])] += 1
            counts["轮"+str(loop)] += 1
            cold = PlanningSession.offline(engine)
            foreign = cold.refresh(h)
            assert foreign == live == session.review(h)
            assert session.inputs(cold.select(foreign,"0"),"0") is None
            assert session.select(session.review(h),"0") is None
            assert session.select(foreign,"0") is None
            assert session.select(deepcopy(live),"0") is None
            for s in SEATS:
                assert not session.permits(live,s)
                old = ticket
                ticket = session.select(live,s)
                assert all(session.inputs(old,x) is None for x in SEATS)
                if s == "J":
                    assert ticket is None
                    continue
                assert session.deliver(ticket,s) == ("轮初商议",H)
                assert session.inputs(ticket,s) == live.payloads
                assert all(session.inputs(ticket,x) is None for x in SEATS if x != s)
            for seat, raw in zip(H, live.payloads, strict=True):
                value = json.loads(raw)
                assert value["scope"] == seat and value["initial"] == first
                assert value["messages"] == public and not value["actions"] and not value["groups"]
                assert value["task"] == ["轮初商议",list(H),None]
            ticket = session.select(live,"0")
            assert session.review(start).record.public.messages == ()
            assert session.inputs(ticket,"0") == live.payloads
            restored = session.refresh(h)
            assert restored == live and not session.inputs(ticket,"0")
            assert session.select(live,"0") is None
            ticket = session.select(restored,"0")
            assert session.inputs(ticket,"0") == live.payloads
            if name in ("乙","乙换角"):
                targets[name] = h, live.payloads
        elif phase == "商议" and first["d"] == 1:
            assert session.deliver(session.select(live,"0"),"0") == ("轮初商议",H)
        else:
            assert session.notice(live,"0") != "轮初商议"
    assert previous is None
    session.close()
    assert not session.inputs(ticket,"0")
    counts["路径"] += 1
    print(name,loop,n,flush=True)


def main():
    baseline()
    with EXE.with_name("status.exe").open("rb") as stream:
        assert hashlib.file_digest(stream,"sha256").hexdigest() == "cd1001dfcf822dfe876325c07f08fc269bc36200f7c28eea8c38a167313ad6c9"
    engine = Engine()
    try:
        with patch("decision.visibility.hash", return_value=0, create=True):
            for case in samples():
                check(engine,*case)
            for a,b in [(("手下",57),("手下",58)),(("代行1",40),("代行1",44)),
                        (("代行1",44),("代行2",44))]:
                assert pairs[a][0] == pairs[b][0] and pairs[a][1] != pairs[b][1]
            assert targets["乙"][1] == targets["乙换角"][1]
            print(dict(counts),flush=True)
            assert (counts["停点"],counts["放行"],counts["同观对"]) == (531,18,17)
            from faults import exercise
            exercise(engine,targets["乙"][0],targets["有"])
    finally:
        engine.close()


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("请开启断言")
    main()
