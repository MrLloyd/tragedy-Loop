"""正式单步作为独立观察来源，终点截回作为第二对照。"""
import json
import runpy
import subprocess
import sys
from collections import Counter
from copy import deepcopy
from pathlib import Path
from unittest.mock import patch

audit = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(audit), str(audit.parents[1])]
import replay as r
from special.check import baseline
from decision.visibility import Session, public_task

S, H = r.seats, r.H
seen, plans, counts = {}, {}, Counter()
collisions = []


def pack(x):
    return json.dumps(x, ensure_ascii=False, sort_keys=True, separators=(",", ":")).encode()


def query(op, id=0, **kw):
    print(json.dumps(dict(op=op, id=id, **kw)), file=proc.stdin, flush=True)
    reply = json.loads(proc.stdout.readline())
    assert "ok" in reply, (op, reply)
    return reply["ok"]


def same(table, key, value, point):
    old, where = table.setdefault(key, (value, point))
    assert old == value, (where, point)


def check(name, config, moves, win):
    q = query
    h = q("initialize", config=config)["id"]
    run = q("expand", h, labels=moves)
    end = run["result"]["id"]
    assert q("outcome", end) == win
    session = Session(q)
    initial = {s: q("observe", h, seat=s)["initial"] for s in S}
    assert all(initial[s] == dict(initial["J"], secret=None) for s in H)
    extra = dict.fromkeys("b t added copy territory limit loop day y2".split())
    extra.update(config["extra"])
    assert initial["J"]["secret"] == dict(config, d=config.get("d"), extra=extra)
    assert initial["0"]["calendar"] == [[d["day"], [d["title"], d["note"]]] for d in config["calendar"]]
    rows, groups = ({s: [] for s in S} for _ in range(2))
    public, actions, trace = [], [], []
    previous = None
    answered = False
    for i, label in enumerate(run["labels"] + [None]):
        point = name, i
        a = session.refresh(h)
        assert not any(session.permits(previous, s) for s in S)
        previous = a
        menu = q("domain", h)
        who, talk = menu["group"], menu["discussion"]
        pick = label.get("pick") if isinstance(label, dict) else None
        arg = pick["arg"] if pick else {}
        kind = next(iter(arg), "")
        expected = {"leader":"首队长", "vote":"轮初商议",
                    "play":"剧作家放置" if who == ["J"] else "主人公放置"}.get(kind)
        if kind == "answer" and not answered:
            expected = "首题商议"
            answered = True
        if arg.get("choice", {}).get("name") == "推理":
            expected = "匿名独答"
        task = public_task(a.record.public)
        actual = task.kind if task else None
        if actual == "后轮待核":
            assert kind in ("area", "vote") and i > 3
            expected = None
        else:
            assert actual == expected, (point, actual, expected)
        counts[actual or menu["mode"]] += 1
        if pick:
            assert menu["mode"] == "选" and who == pick["group"]
            assert talk == (who if kind in ("leader","vote","answer") else H if config["talk"] else [])
        else:
            assert menu["mode"] == ("终局" if label is None else "自动" if label == "auto" else "抽")
        assert bool(a.inputs) == bool(expected)
        assert (a.status == "已核窗口") == bool(expected)
        if not pick:
            assert not a.payloads and not a.window
        if expected:
            assert who == pick["group"] and list(a.window) == talk
            slots = [] if expected == "匿名独答" else H if kind == "play" and talk and who != ["J"] else who
            assert list(task.slots) == slots and task.actor == (who[0] if kind == "play" else None)
            assert [x.scope for x in a.inputs] == (slots or ["匿名"])
        p = pack([initial["0"], public])
        same(plans, p, (task, tuple(b for x,b in zip(a.inputs,a.payloads) if x.scope != "J")), point)
        assert a.record.public.initial == pack(initial["0"])
        assert a.record.author.initial == pack(initial["J"])
        for view, msgs, gs, acts in [(a.record.public, public, [], []),
                                     (a.record.author, rows["J"], groups["J"], actions)]:
            assert pack([view.messages, view.groups]) == pack([msgs, gs])
            assert [(n,json.loads(b)) for n,b in view.actions] == acts
        assert a.record.letters == tuple(tuple(tuple(v) for k,v in rows[s] if k=="字母") for s in H)
        assert len(a.payloads) == len(a.inputs)
        for x,b in zip(a.inputs,a.payloads):
            j = x.scope == "J"
            assert b == pack(dict(scope=x.scope, settings=[r.digest,"投影1","输入1","无分布",0,0],
                                  task=[actual,slots,task.actor], initial=initial["J" if j else "0"],
                                  messages=rows["J"] if j else public, groups=groups["J"] if j else [],
                                  actions=actions if j else []))
        vs = {}
        for s in S:
            obs = dict(initial=initial[s],messages=rows[s])
            assert q("observe", h, seat=s) == obs == q("observe", end, seat=s,length=i)
            if s in H:
                assert q("observeGrouped",end,audience=s,length=i)["choiceGroups"] == groups[s]
            v = pack([public,obs,groups[s],actions if s=="J" else []])
            vs[s] = v
            notice, allowed = a.notice(s), session.permits(a,s)
            assert notice == (expected if expected and s in (slots or who) else None)
            assert allowed == bool(expected and s in who and (kind=="play" or expected=="匿名独答"))
            same(seen,(s,v),(notice,allowed,a.payloads if s=="J" and allowed else ()),point)
        trace.append((p,vs,who,talk,a.payloads))
        if not label:
            assert menu["mode"] == "终局" and q("outcome",h) == win
            break
        if kind == "play":
            other = Session(q)
            cold = other.refresh(h)
            assert cold.payloads == a.payloads == session.review(h).payloads
            assert all(b is not c for b,c in zip(cold.payloads,a.payloads))
            assert not session.permits(cold,who[0]) and not other.permits(a,who[0])
            past = session.review(h)
            assert session.permits(a,who[0]) and not session.permits(past,who[0])
            assert all(b is c for b,c in zip(past.payloads,a.payloads))
            if name == "转队" and who == ["2"]:
                faults(q,h,who[0])
        if pick and who == ["J"]:
            actions.append((len(rows["J"]),arg))
        step = q("step",h,label=label)
        h = step["id"]
        batch = Counter()
        for msg in step["entry"]["messages"]:
            aud = msg["audience"]
            row = [msg["kind"],msg["args"]]
            if set(aud) == set(S):
                assert aud == S
                public.append(row)
            for s in aud:
                rows[s].append(row)
                if row[0] == "选择":
                    batch[s] += 1
        for s,n in batch.items():
            groups[s].append([n])
    print(name,len(trace),"切点通过",flush=True)
    collisions.extend(k for (_,k),bucket in session._cache.buckets.items() if len(bucket)>1)
    return trace


def faults(q,h,actor):
    # 改写协议响应只测防御边界，不计入可达路径。
    def changed(op,handle,**kw):
        value = q(op,handle,**kw)
        if fail and op == "state":
            first = next(m for e in value["log"] for m in e["messages"]
                         if set(m["audience"]) == set(S))
            first["audience"].reverse()
        return value

    fail = False
    test = Session(changed)
    prior = test.refresh(h)
    assert test.permits(prior,actor)
    fail = True
    try:
        test.refresh(h)
    except ValueError:
        assert test.notice(prior,actor) is None and not test.permits(prior,actor)
    else:
        raise AssertionError("全席逆序未拒绝")
    fail = False
    def interrupted(op,handle,**kw):
        if fail and op == "domain":
            raise TimeoutError
        return q(op,handle,**kw)
    live = Session(interrupted)
    old = live.refresh(h)
    assert live.permits(old,actor)
    fail = True
    try:
        live.refresh(h)
    except TimeoutError:
        assert old.notice(actor) and not live.permits(old,actor)
    else:
        raise AssertionError("异常刷新未撤权")


def pairs(t):
    a,b = t["手下"][57:59]
    assert a[0] == b[0] and a[2:4] == (["J"],[]) and b[2:4] == (H,H)
    assert a[4] == b[4] == ()
    assert [s for s in S if a[1][s] != b[1][s]] == ["J"]
    assert t["手下"][1][:2] == t["手下"][2][:2]
    assert t["手下"][1][2] == [] and t["手下"][2][2] == ["J"]
    a,b = t["癸转"][2:4]
    assert a[0] == b[0] and a[1]["J"] == b[1]["J"]
    assert all(a[1][s] != b[1][s] for s in H)
    a,b = t["癸转"][97],t["换C"][97]
    assert a[0] == b[0] and a[4] == b[4] and a[2] == ["1"] and b[2] == ["0"]
    assert [s for s in S if a[1][s] != b[1][s]] == ["0","1"]
    for n in range(13,17):
        a,b = t["转队"][n],t["换暗牌"][n]
        assert a[0] == b[0] and a[4] == b[4]
        assert [s for s in S if a[1][s] != b[1][s]] == ["J"]
    assert t["转队"][17][0] != t["换暗牌"][17][0]
    assert [x[2] for x in t["转队"][13:16]] == [["2"],["0"],["1"]]
    assert all(a[0] == b[0] for a,b in zip(t["代行1"],t["代行2"],strict=True))
    assert t["代行1"][44][2] != t["代行2"][44][2]
    assert t["代行1"][44][1]["1"] == t["代行2"][44][1]["1"]
    print("后轮、轮前静默、抽取、独答、暗置、代行反例及故障注入通过")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("须开启断言")
    baseline()
    extra = runpy.run_path(str(audit/"coverage/check.py"))["cases"]
    cases = {n:(c,m,w) for n,c,m,w in (*r.fixtures(),*extra())}
    c,m,w = deepcopy(cases["甲"])
    c["talk"] = 1
    m[0]["pick"]["arg"]["leader"]["i"] = 2
    for i,s in zip((4,5,6,9),"2012"):
        m[i]["pick"]["group"] = [s]
    cases["转队"] = c,m,w
    m = deepcopy(m)
    m[3]["pick"]["arg"]["play"]["targets"] = ["神社","学校","医生"]
    cases["换暗牌"] = c,m,w
    c,m,w = deepcopy(cases["癸对"])
    m[1]["draw"]["order"] = "CAB"
    m[-1]["pick"]["group"] = ["0"]
    cases["换C"] = c,m,["0"]
    for i,row in enumerate(r.cases):
        cases[f"基准{i:02}"] = row["config"],row["inputs"],row["result"]["finish"]["who"]
    traces = {}
    with patch("decision.visibility.hash",return_value=0,create=True):
        for name in cases:
            with subprocess.Popen([r.exe],stdin=-1,stdout=-1,encoding="utf8") as proc:
                traces[name] = check(name,*cases[name])
    pairs(traces)
    assert collisions and all(k == 0 for k in collisions)
    print("同槽多值桶",len(collisions))
    print("切点",counts.total(),"公开类",len(plans),"逐席类",len(seen))
    print(dict(counts))
