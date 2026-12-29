"""仅验收用。同步篡改多列只测试结构，不能证明来源。"""
from unittest.mock import patch
from decision.visibility.planning import PlanningSession


def exercise(engine, good, hand):
    session = PlanningSession.offline(engine)
    original = engine.call
    row = ["角色","手下","=","学校","活",";"]
    faults = {
        "半行": row[:-1], "重复": row*2, "撤下": row[:3]+["撤下",";"],
        "未知区": row[:3]+["未知","活",";"], "远方": row[:3]+["远方","活",";"],
        "死": row[:4]+["死",";"], "额外列": row[:-1]+["多",";"],
        "重复阶段": ["阶段","=","轮初",";"], "空键": ["角色","","=","学校","活",";"],
    }

    def inject(op, **kw):
        data = original(op, **kw)
        if op == "domain":
            if case == "域":
                data["discussion"] = []
            if case == "标签":
                data["labels"] = []
            if case == "自动":
                data["mode"] = "自动"
        if op == "observe" and kw["seat"] == "2":
            if case == "回查":
                raise RuntimeError("模拟中断")
            if case == "初见":
                data["initial"]["talk"] = False
            if case == "缺列":
                data["messages"].pop()
        if op == "state":
            panels = [m for edge in data["log"] for m in edge["messages"] if m["kind"] == "盘面"]
            first = next(m for m in panels if "轮初" in m["args"])
            if case == "受众":
                first["audience"].pop()
            if case == "整行":
                tokens = first["args"]
                i = tokens.index("手下")-1
                del tokens[i:i+6]
            rows = [m["args"] for m in panels]
        elif op == "observe":
            rows = [a for k,a in data["messages"] if k == "盘面"]
        else:
            return data
        tokens = next(a for a in rows if "轮初" in a)
        if case in faults:
            tokens.extend(faults[case])
        if case == "缺首证":
            tokens[tokens.index("轮初")] = "1"
        if case == "跳轮":
            next(a for a in rows if "轮" in a)[2] = "8"
        return data

    cases = [*faults,"域","标签","自动","回查","初见","缺列","受众","整行","缺首证","跳轮"]
    for case in cases:
        frame = session.refresh(good)
        ticket = session.select(frame,"0")
        assert session.inputs(ticket,"0")
        with patch.object(engine,"call",side_effect=inject):
            try:
                read = session.review if case == "回查" else session.refresh
                read(hand if case == "整行" else good)
            except (ValueError, RuntimeError):
                pass
            else:
                raise AssertionError(case)
        assert session.inputs(ticket,"0") is None
        assert session.notice(frame,"0") is None and session.select(frame,"0") is None
    print("故障停发及撤票",len(cases))
