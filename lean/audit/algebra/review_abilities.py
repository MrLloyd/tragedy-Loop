"""从有效制作及协议选择检查御神木、童谣和拒绝分支，运行于 lean 目录。"""
from friendly_policy import configuration, independent, ROOT, OTHER
from retry_raw import ASK, NO, H, SEATS, labels, choice
from review_flow import script, day, card, pick, play, end, ask


def turn(j, actor, give=1, uneasy="学校"):
    leader, second, third = [str((j - 1 + q) % 3) for q in range(3)]
    return [play("J", ["不安+1", "密谋+1", "横向移动"], [uneasy, "都市", "神社"]),
            play(leader, [f"友好+{give}"], [actor]),
            play(second, ["友好+1"], ["都市"]), play(third, ["友好+1"], ["学校"]), end("J")]


def run(cfg, actions, name):
    prefix = [pick(H, "leader", i=0), end("J")]
    start, playthrough, state, replay, *views = ask(
        dict(op="initialize", config=cfg), dict(op="expand", id=0, labels=prefix + actions),
        dict(op="state", id=1), dict(op="domain", id=1),
        *(dict(op="observe", id=1, seat=i) for i in SEATS))
    assert "ok" in start and "ok" in playthrough, (start, playthrough)
    trace, now = state["ok"]["log"], state["ok"]["now"]
    assert now["pc"] == "六友好" and replay["ok"]["labels"] == [end(str(now["day"] - 1))]
    assert not now["followTargets"] and not now["friendRejected"]
    for who, view in zip(SEATS, views, strict=True):
        messages = [m for event in trace for m in event["messages"] if who in m["audience"]]
        assert view["ok"]["messages"] == [[m["kind"], m["args"]] for m in messages]
    print(name, len(trace), now["dead"], now["friendUses"], flush=True)
    return now, [e["after"] for e in trace]


def both_tree():
    ordinary = script("FS", 1, [6], [card("御神木", "主谋", "神社"), card("巫女", "平民", "神社"),
                                     card("男学生", "传谣人", "学校")])
    puppet = ahr("御神木", "神社", 1, day("AHR", 1, "冲动杀人", "医生"))
    puppet["roster"].append(card("巫女", "平民", "神社"))
    for cfg in (ordinary, puppet):
        now, log = run(cfg, turn(1, "御神木", 2)[:-1] + [
            choice("J", "强制", "J", "巫女", "友", ";"), end("J"),
            choice("0", "能力", "御神木", "移交", "", "御神木", "巫女", "友")], cfg["m"] + " 御神木")
        t = next(s for s in log if s["pc"] == "六友好")
        assert all([[a, "友"], 1] in t["tokens"] for a in ("巫女", "御神木"))
        assert not t["friendTree"] and now["friendTree"] == [[1, 1]]
        assert [["巫女", "友"], 2] in now["tokens"] and not now["friendUses"]
        assert not any(s["pc"] == "拒绝判定" for s in log)


def ahr(actor, origin, days, calendar, **extra):
    cast = [card("医生", "关键人物", "医院"), card("护士", "主谋", "医院"),
            card("男学生", "魔笛手", "学校", "布道者"), card("女学生", "传谣人", "学校"),
            card("职员", "平民", "都市"), card("刑警", "平民", "都市"), card(actor, "童谣", origin)]
    return dict(script("AHR", 2, [8, 11], cast, [calendar], **extra), days=days)


def chorus():
    incident = day("AHR", 1, "冲动杀人", "医生")
    kill = [end("0"), choice("J", "事件参数", "J", "护士", ";")]
    accept = choice("J", "接受")
    # 转附在首段确定受益者之后由主人公另选。转移前后共用同一次声明。
    prefix = turn(1, "UP主", 2, "医生") + kill + [choice("J", "强制", "J", "男学生", ";"), end("J")]
    prefix += turn(2, "UP主") + [choice("1", "友好", "UP主", "1", "学校", "", "男学生"), accept]
    for move in (True, False):
        selected = choice("1", "转附", "女学生") if move else choice("1", "放弃")
        now, rows = run(ahr("UP主", "远方", 2, incident), prefix + [selected], f"AHR.I12 转附 {move}")
        old = next(s for s in rows if s["pc"] == "转附")
        done = next(s for s in rows if s["pc"] == "友好完成")
        assert old["activeUse"] == done["activeUse"]
        assert done["followTargets"] == (["女学生"] if move else [])
        assert set(now["dead"]) == ({"男学生", "护士", "女学生"} if move else {"男学生", "护士"})
    # 从神社出发时无尸卡可锁，移至医院后补选护士，护士先复活加友，再受童谣。
    prefix = turn(1, "仙人", 2, "医生") + kill + [end("J")] + turn(2, "仙人", 2)
    prefix += [end("1"), end("J")] + turn(3, "仙人")
    now, rows = run(ahr("仙人", "神社", 3, incident, limit=2), prefix + [
        choice("2", "友好", "仙人", "1", "神社", "", "医院"), accept, choice("2", "复活", "护士")],
        "AHR.I12 复活补选")
    done = next(s for s in rows if s["pc"] == "友好完成")
    assert done["dead"] == [] and done["followTargets"] == ["护士"]
    assert now["dead"] == ["护士"] and [["护士", "友"], 2] in now["tokens"]
    # 公开名调用嵌套的两段选择。真实发生表应保持空。
    prefix = turn(1, "AI", 2) + [end("0"), end("J")] + turn(2, "AI")
    dream = dict(day("AHR", 7, "空想事件", "医生"), day=2)
    now, rows = run(ahr("AI", "都市", 2, dream), prefix + [
        choice("1", "友好", "AI", "1", "都市", "", "2"), accept,
        choice("1", "事件参数", "1", "次元歪曲", ";"),
        choice("1", "事件参数", "1", "职员", "放弃", ";"),
        choice("1", "事件参数", "1", "刑警", ";")], "AHR.I12 AI E7→E5")
    done = next(s for s in rows if s["pc"] == "友好完成")
    assert set(done["followTargets"]) == set(now["dead"]) == {"职员", "刑警"}
    assert not done["dead"] and not now["occurred"] and len(now["friendUses"]) == 1


def roster():
    # 首轮转校生第二天登场、神灵不到场。临时工三枚日末死，次日衍生卡使用其原配。
    cast = [card("临时工", "主谋", "都市"), card("男学生", "传谣人", "学校"),
            card("局外人", "关键人物", "学校"), card("模仿犯", None, "都市"),
            card("转校生", "平民", "学校"), card("神灵", "平民", "神社"),
            card("黑猫", "平民", "神社"), card("大人物", "平民", "都市")]
    cfg = dict(script("FS", 1, [6], cast, [day("FS", 5, "自杀", "黑猫")],
                      loop=2, day=2, territory="医院", copy="男学生"), days=2, loops=2, d=1)
    leader = pick(H, "leader", i=0)
    stop = pick(H, "vote", giveUp=True)
    seq = [leader, pick(H, "vote", giveUp=False), end("J"),
           play("J", ["不安+1","密谋+2","横向移动"], ["学校","临时工","神社"]),
           play("0", ["友好+1"], ["临时工"]), play("1", ["友好+1"], ["都市"]),
           play("2", ["友好+1"], ["学校"]), end("J"), end("0"), end("J")]
    seq += turn(2, "临时工？")[:-1] + [
        choice("J", "能力", "FS.R6", "密", "", "都市"), end("J"), end("1"), end("J"), stop]
    answers = [pick(H, "answer", key=[q["name"], "单"],
                    role=q["role"]["front"] if q["role"] else "传谣人") for q in cast]
    _, history, state, menu, _, result = ask(
        dict(op="initialize", config=cfg), dict(op="expand", id=0, labels=seq),
        dict(op="state", id=1), dict(op="domain", id=1),
        dict(op="expand", id=1, labels=answers), dict(op="outcome", id=2))
    assert "ok" in history and result == {"ok": H}
    trace = state["ok"]["log"]
    first, second = [s["after"] for s in trace if s["after"]["pc"] == "后手放置"]
    assert set(dict(first["loc"])) == {q["name"] for q in cast} - {"转校生", "神灵"}
    assert dict(first["roleMap"])["临时工"] == ["平民", None] and first["territory"] == "医院"
    assert first["tokens"] == [[["神社", "密"], 1]]
    assert second["dead"] == ["临时工"] and second["occurred"] == [1]
    assert ["转校生", "学校"] in second["loc"] and ["临时工？", "都市"] in second["loc"]
    assert "神灵" not in dict(second["loc"]) and dict(second["roleMap"])["临时工？"] == ["主谋", None]
    assert any(m["kind"] == "无现象" for e in trace for m in e["messages"])
    questions = {tuple(q["pick"]["arg"]["answer"]["key"]) for q in menu["ok"]["labels"]}
    assert questions == {(q["name"], "单") for q in cast}
    print("K1、K5", len(trace), "步，黑猫、转校生、神灵、临时工、模仿犯、局外人，八题正确")
    paired = ahr("AI", "都市", 1, day("AHR", 6, "次元转换", "医生"))
    paired.update(d=1, extra={"copy":"男学生"})
    paired["roster"].append(card("模仿犯", None, "都市"))
    _, _, menu = ask(dict(op="initialize", config=paired), dict(op="expand", id=0, labels=[leader, stop]),
                     dict(op="domain", id=1))
    questions = {tuple(q["pick"]["arg"]["answer"]["key"]) for q in menu["ok"]["labels"]}
    assert questions == {(q["name"], side) for q in paired["roster"]
                         for side in (["表","里"] if q["name"] in ("男学生","模仿犯") else ["单"])}


def branches(call, ordinary):
    # 同一公开历史，一局为必定拒绝，另一局为普通无视选择拒绝。
    root = call("initialize", config=configuration(12, ordinary))["id"]
    head = call("expand", id=root, labels=[a for a, _ in labels(True, ordinary)])["result"]["id"]
    deny = [NO if ordinary else "auto", "auto"]
    common = call("replay", id=head, labels=([ASK] + deny) * 29)["id"]
    raw = call("domain", id=common)["labels"]
    assert ASK in raw and OTHER in raw
    records = {}
    for a, b in [(ASK, OTHER), (OTHER, ASK)]:
        branch = call("replay", id=common, labels=[a] + deny)["id"]
        kept = [x for x in raw if x != a]
        assert call("effective", id=branch)["labels"] == kept
        fork = call("replay", id=branch, labels=[b] + deny)["id"]
        assert call("effective", id=fork)["labels"] == [x for x in kept if x != b]
        assert call("effective", id=branch)["labels"] == kept
        assert call("effective", id=common)["labels"] == call("domain", id=fork)["labels"] == raw
        # 从头按同一串原始边重放，四席截回和重新查询结果相同。
        replay = call("replay", id=head, labels=([ASK] + deny) * 29 + [a] + deny + [b] + deny)["id"]
        assert call("state", id=replay) == call("state", id=fork)
        assert call("effective", id=replay) == call("effective", id=fork)
        count = len(call("state", id=common)["log"])
        for seat in SEATS:
            assert call("observe", id=fork, seat=seat, length=count) == call("observe", id=common, seat=seat)
            records[str(a), seat] = call("observe", id=fork, seat=seat)
    return records


if __name__ == "__main__":
    both_tree()
    chorus()
    roster()
    with independent(ROOT / ".lake/build/bin/algebra.exe") as engine:
        first, second = (branches(engine, ordinary) for ordinary in (False, True))
        for k, observation in first.items():
            assert (observation == second[k]) == (k[1] != "J")
        print("WM 12 人，普通与必定拒绝，两个分支各重放 31 次，四席投影与有效集合通过")
