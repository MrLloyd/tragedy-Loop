"""从合法制作重演 MC.E11 发生与调用。检查时点、记录、席位隔离和胜负。"""
from review_flow import script, day, card, pick, play, end, ask


def silver():
    cards = [card("医生", "关键人物", "医院"), card("护士", "杀手", "医院"),
             card("职员", "主谋", "都市"), card("AI", "亲友", "都市"),
             card("男学生", "杀人狂", "学校", source="MC.R9"),
             card("女学生", "杀人狂", "学校", source="MC.R10")]
    cfg = script("MC", 4, [9, 10], cards, [dict(day("MC", 11, "银色子弹", "AI"), day=2)])
    cfg["days"] = 2
    heroes = ["0", "1", "2"]
    seats = ["J"] + heroes
    picks = [pick(heroes, "leader", i=0), end("J"),
             play("J", ["不安+1", "密谋+1", "横向移动"], ["AI", "都市", "神社"]),
             play("0", ["友好+2"], ["AI"]), play("1", ["友好+1"], ["都市"]),
             play("2", ["友好+2"], ["医生"]), end("J"), end("0"), end("J"),
             play("J", ["不安+1", "密谋+1", "横向移动"], ["学校", "都市", "神社"]),
             play("1", ["友好+1"], ["AI"]), play("2", ["友好+1"], ["学校"]),
             play("0", ["友好+1"], ["医生"]), end("J")]
    call = pick("1", "choice", name="友好", args=["AI", "1", "都市", "", "2"])
    doc = pick("1", "choice", name="友好", args=["医生", "1", "医院", "", "护士", "1"])
    for invoking in (True, False):
        labels = picks + ([call, doc] if invoking else []) + [end("1")]
        start, run, state, result, *views = ask(
            dict(op="initialize", config=cfg), dict(op="expand", id=0, labels=labels),
            dict(op="state", id=1), dict(op="outcome", id=1),
            *(dict(op="observe", id=1, seat=seat) for seat in seats))
        assert "ok" in start and "ok" in run, (start, run)
        assert result == {"ok": heroes}, result
        now = state["ok"]["now"]
        log = state["ok"]["log"]
        second = [e["after"] for e in log if e["after"]["day"] == 2]
        assert any(s["pc"] == "七调用" for s in second) == invoking
        assert any(s["phase"] == "7" for s in second) != invoking
        assert now["occurred"] == ([] if invoking else [2])
        assert now["demands"] == ["立即结束"] and not now["eventEnd"]
        assert now["meter"] == 0
        assert ([["护士", "不安"], 1] in now["tokens"]) == invoking
        for seat, view in zip(seats, views, strict=True):
            seen = view["ok"]["messages"]
            assert seen == [[m["kind"], m["args"]] for e in log for m in e["messages"] if seat in m["audience"]]
            assert seen.count(["事件", ["银色子弹", "发生"]]) == int(not invoking)
            assert seen.count(["无现象", ["银色子弹"]]) == int(not invoking)
            assert seen.count(["发生依据", ["MC.E11", "2", "1", "AI"]]) == int(not invoking and seat == "J")
            assert seen.count(["参数", ["2"]]) == int(invoking and seat == "1")
        print("MC.E11", "六段调用再用医生" if invoking else "七段实际发生", len(log), now["occurred"], result)


if __name__ == "__main__":
    silver()
