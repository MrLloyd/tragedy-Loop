"""只在验收端从合法制作推进。禁止把真实菜单传给模拟。"""
from copy import deepcopy
from author_view import check as b
from lean.audit.algebra.review_flow import end
from decision.visibility import Session
from preview.adapter import Turn
from fold import flags


def targets(e):
    for sister in (True, False):
        c, m = b.r.fs([1])
        if sister:
            c["roster"] += [b.card("妹妹", "平民", "神社"), b.card("住院患者", "平民", "医院")]
        else:
            c = deepcopy(b.r.cases[9]["config"])
            c["calendar"] = [dict(b.day("MC", 5, "可疑信件", "AI"), day=3)]
            c["roster"][0].update(name="AI", origin="都市")
        c["days"] = 3
        h = e.call("initialize", config=c)["id"]
        q = lambda op, handle, **kw: e.call(op, id=handle, **kw)
        session = Session(q)
        made = None

        def advance(*labels):
            nonlocal h
            h = q("expand", h, labels=labels)["result"]["id"]

        def inspect(pc, key, member, present):
            nonlocal made
            state = q("state", h)["now"]
            assert state["pc"] == pc
            turn = Turn(e, h, c, made)
            made = turn.made
            a = session.refresh(h)
            if pc != "后手放置":
                assert not a.inputs and all(not session.notice(a, s) for s in b.S)
            j = a.record.author
            rebuilt = flags(j, b.recover)
            assert all(v == set(state["limits"][k]) for k, v in rebuilt.items())
            assert (member in rebuilt[key]) == present
            panel = turn.panel(viewer="J")["characters"]
            label = {"free":"取消禁行", "locked":"不可移动"}[key]
            assert (label in panel[member]["flags"]) == present
            return j.messages

        advance(*m[:3])
        for i, s in enumerate("012" if sister else "01"):
            advance(b.play("J", ["不安+1", "密谋+1", "横向移动"],
                           ["学校", "都市", "医生" if sister and not i else "神社"]),
                    b.play(s, ["友好+2"], ["妹妹" if sister else "AI"]),
                    b.play(str((i+1)%3), ["友好+1"], ["医院"]),
                    b.play(str((i+2)%3), ["友好+1"], ["学校"]),
                    *([m[7]] if sister else []), end("J"))
            if i < (2 if sister else 1):
                advance(end(s), end("J"))
        if sister:
            advance(b.pick("2", "choice", name="友好", args=["妹妹","1","神社","","医生","2"]))
            before = inspect("妹妹内调", "free", "住院患者", False)
            advance(b.pick("2", "choice", name="友好", args=["医生","2","神社",""]))
            after = inspect("六友好", "free", "住院患者", True)
            assert ("友好声明", ("医生","2")) in after[len(before):]
        else:
            advance(b.pick("1", "choice", name="友好", args=["AI","1","都市","","3"]))
            before = inspect("七段", "locked", "职员", False)
            opts = q("page", h, offset=0, size=32)
            label = next(x for x in opts if "职员" in x["pick"]["arg"]["choice"]["args"]
                         and "医院" in x["pick"]["arg"]["choice"]["args"])
            assert label["pick"]["group"] == ["1"]
            advance(label)
            after = inspect("六友好", "locked", "职员", False)
            assert not any(k in ("选择","参数") for k,_ in after[len(before):])
            advance(end("1"), end("J"))
            inspect("后手放置", "locked", "职员", True)
    print("妹妹内调、AI 私参调用与次日禁移通过")
