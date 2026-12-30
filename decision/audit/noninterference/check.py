"""根目录运行，仅输出统计。"""
from collections import Counter
from copy import deepcopy
import json
import runpy
from pathlib import Path
import sys
from unittest.mock import patch

AUDIT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(AUDIT), str(AUDIT/"stopping")]
from author_view import check as base
from decision.visibility import Session, SEATS, H
from targets import targets
import probe

pack = base.pack
stats = Counter()
empty = ((None, False),)*4


def delivery(session, a):
    return tuple((session.notice(a,s), session.permits(a,s)) for s in SEATS)


def examine(q, c, moves, winner):
    start = q("initialize", 0, config=c)["id"]
    result = q("expand", start, labels=moves)
    last = result["result"]["id"]
    assert q("outcome", last) == winner
    log = q("state", last)["log"]
    assert [edge["label"] for edge in log] == result["labels"]
    initial = {s:q("observe", start, seat=s)["initial"] for s in SEATS}
    assert initial["J"]["secret"]["roster"] == c["roster"]
    assert all(initial[s] == dict(initial["J"], secret=None) for s in H)
    rows = {s:[] for s in (*SEATS,"P")}
    actions, groups, history, opened = [], [], [], {}
    session = Session(q)
    previous = None
    first = {}
    h = start
    for n in range(len(log)+1):
        history.append(tuple(tuple(rows[s]) for s in ("P",*SEATS)))
        if n == len(log) or log[n]["label"] != "auto" or n in (16,17,58,59,98):
            a = session.refresh(h)
            if previous:
                assert delivery(session, previous) == empty
            previous = a
            p,j = a.record.public,a.record.author
            assert (p.messages,j.messages) == history[-1][:2]
            assert (j.actions,j.groups) == (tuple(actions),tuple(groups))
            assert json.loads(j.initial)==initial["J"] and json.loads(p.initial)==initial["0"]
            menu = q("domain", h)
            group, discussion = tuple(menu["group"]), tuple(menu["discussion"])
            route = delivery(session,a)
            trace = []
            if not a.inputs:
                assert route == empty and not a.payloads
            else:
                assert menu["mode"]=="选" and a.status=="已核窗口"
                kind = a.inputs[0].task.kind
                solo = kind=="匿名独答"
                placement = kind in ("主人公放置","剧作家放置")
                if solo:
                    assert not discussion
                    assert group == tuple(s for s in H if ("字母",("C",)) in rows[s])
                slots = () if solo else H if kind=="主人公放置" and discussion else group
                actor = group[0] if placement else None
                for s,(hint,permit) in zip(SEATS,route):
                    assert hint == (kind if s in (group if solo else slots) else None)
                    assert permit == ((solo or placement) and s in group)
                for scope, payload in zip(slots or ("匿名",),a.payloads,strict=True):
                    own = scope=="J"
                    expected = dict(scope=scope, task=[kind,slots,actor],
                        settings=[base.r.digest,"投影1","输入1","无分布",0,0],
                        initial=initial["J" if own else "0"], messages=rows["J" if own else "P"],
                        actions=[(i,json.loads(arg)) for i,arg in actions] if own else [],
                        groups=groups if own else [])
                    trace.append(probe.checked(payload,pack(expected)))
                    stats[scope] += 1
                first.setdefault(kind,(h,a))
            opened[n] = (tuple(trace),route,group,discussion)
            stats["检查"] += 1
        if n == len(log):
            break
        edge = log[n]
        label = edge["label"]
        step = q("step", h, label=label)
        h = step["id"]
        assert step["entry"]["messages"] == edge["messages"]
        if isinstance(label,dict) and label.get("pick",{}).get("group")==["J"]:
            actions.append((len(rows["J"]),pack(label["pick"]["arg"])))
        count = 0
        for msg in edge["messages"]:
            item = msg["kind"],tuple(msg["args"])
            audience = set(msg["audience"])
            if audience == set(SEATS):
                rows["P"].append(item)
            for s in audience:
                rows[s].append(item)
            count += item[0]=="选择" and "J" in audience
        if count:
            groups.append((count,))
    # 终点后按反序切席回看，不能把曾读过的本人列或未来写回策略值。
    for h, old in reversed(list(first.values())):
        for seat in reversed(SEATS):
            q("observe", last, seat=seat)
        warm = session.review(h)
        cold = Session(q).refresh(h)
        assert warm == cold == old
        assert all(x is y and x is not z for x,y,z in zip(
            warm.payloads,old.payloads,cold.payloads,strict=True))
        assert delivery(session,warm)==delivery(session,cold)==delivery(session,old)==empty
        assert session.refresh(h)==old
        stats["回看"] += 1
    stats["碰撞桶"] += sum(len(bucket)>1 for bucket in session._cache.buckets.values())
    return initial, history, opened


def compare(left,right):
    a,x,u = left
    b,y,v = right
    # 首差计入初见。J 本人行动另在实际投影处核对。
    def first(i,s):
        if a.get(s,a["0"]) != b.get(s,b["0"]):
            return 0
        return next((n for n,(l,r) in enumerate(zip(x,y)) if l[i]!=r[i]),None)
    return tuple(first(i,s) for i,s in enumerate(("P",*SEATS)))


def audit(q):
    extra = runpy.run_path(str(AUDIT/"coverage/check.py"))["cases"]
    cases = {k:deepcopy((c,m,w)) for k,c,m,w in (*base.r.fixtures(), *extra())
             if k in ("乙","乙竖","乙换角","手下","代行1","代行2","癸对","癸转")}
    c,m,w = cases["乙"]
    cases["开议"] = dict(c,talk=1),m,w
    for name in ("乙","乙换角"):
        c,m,w = deepcopy(cases[name])
        c["calendar"][0]["actor"]="男学生"
        m[3]["pick"]["arg"]["play"]["targets"][0]="男学生"
        m[4]=base.play("0",["不安+1"],["男学生"])
        cases[name+"揭示"]=c,m,w
    c,m,_ = deepcopy(cases["癸对"])
    m[1]["draw"]["order"]="CAB"
    m[-1]["pick"]["group"]=["0"]
    cases["换C"]=c,m,["0"]
    runs = {k:examine(q,*args) for k,args in cases.items()}
    def at(k,n):
        return runs[k][2][n]
    def diff(l,r):
        d = compare(runs[l],runs[r])
        print(l,r,"首差（公开、J、三主人公）", *("-" if i is None else i for i in d))
        return d
    assert diff("乙","乙竖")== (17,17,14,17,17)
    assert diff("乙","乙换角")== (None,0,None,None,None)
    assert diff("乙揭示","乙换角揭示")[0]==59
    assert diff("代行1","代行2")== (None,41,None,45,45)
    assert diff("癸对","换C")== (98,98,3,3,98)
    # 真实字母已分化，检查两轮实际 J 任务，避免只比较空结果。
    author_calls = [n for n,(trace,route,_,_) in runs["癸对"][2].items()
                    if n>3 and route[0][1] and trace]
    assert len(author_calls)==2
    assert all(at("癸对",n)==at("换C",n) for n in author_calls)
    print("换字母后两轮 J 输入及模拟一致",*author_calls)
    for n in (14,15,16):
        assert at("乙",n)==at("乙竖",n)
    for n in (13,14,15,67,68,69):
        assert at("乙",n)==at("乙换角",n)
    assert at("乙",12)[0]!=at("乙换角",12)[0]
    assert at("乙揭示",13)==at("乙换角揭示",13)
    assert at("乙揭示",73)[0]!=at("乙换角揭示",73)[0]
    assert any(k=="揭示" for k,_ in runs["乙换角揭示"][1][59][0])
    assert [len(at("乙",n)[0]) for n in (2,13,56)]==[3,1,0]
    assert len(at("开议",13)[0])==3
    for n,count in ((12,0),(66,1)):
        data=json.loads(at("乙",n)[0][0][0])
        assert sum(k=="轮末失败依据" for k,_ in data["messages"])==count
    hand = runs["手下"][1]
    assert hand[57][0]==hand[58][0] and hand[57][2:]==hand[58][2:]
    assert hand[57][1]!=hand[58][1]
    assert at("手下",57)==((),empty,("J",),())
    assert at("手下",58)==((),empty,H,H)
    for s in "12":
        k="代行"+s
        assert runs[k][1][40][2:]==runs[k][1][44][2:]
        assert at(k,40)[:3]==((),empty,("J",))
        assert at(k,44)[:3]==((),empty,(s,))
    assert at("癸对",97)[0]==at("换C",97)[0]==at("癸转",97)[0]
    assert at("癸对",97)[1]!=at("换C",97)[1]
    assert at("癸转",98)[:2]==((),empty)
    assert at("癸转",99)[2:]==(("0","2"),("0","2"))
    return runs


if __name__=="__main__":
    if not __debug__:
        sys.exit("须开启断言")
    base.prepare()
    probe.negatives()
    engine=base.Engine()
    try:
        targets(engine)
        def query(op,handle,**kw):
            return engine.call(op,id=handle,**kw)
        ordinary=audit(query)
        with patch("decision.visibility.hash",lambda value:0,create=True):
            assert ordinary==audit(query)
        assert stats["碰撞桶"]>0
        print("两轮累计",dict(stats))
    finally:
        engine.close()
