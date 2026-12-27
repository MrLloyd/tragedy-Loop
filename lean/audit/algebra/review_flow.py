"""F2、F4、G5、G6、G9 的交叉反例。只输入制作及选择，预期来自原文和数学关系。"""
import json
import subprocess
from itertools import permutations
from pathlib import Path


def card(name, role, origin, back=None, source=None):
    return dict(name=name, role=None if role is None else dict(front=role, back=back),
                origin=origin, sources=[] if source is None else [[source, 1]])


def script(module, y, x, cards, events=(), **extra):
    req = dict(m=module, seats=4, talk=0, special="", loops=1, days=1, calendar=list(events),
               title="制作与轮末", y=f"{module}.R{y}", x=[f"{module}.R{i}" for i in x],
               roster=cards, extra=extra)
    if module != "LL":
        req["d"] = 0
    return req


def day(module, number, name, actor):
    return dict(day=1, event=f"{module}.E{number}", title=name, actor=actor, note="", secret="")


def casting():
    # 密钥印刷特性为空，但捏造的秘密在制作时已授予无视友好。
    base = [card("医生", "主谋", "医院"), card("护士", "魔女", "医院"),
            card("男学生", "监视者", "学校"), card("妹妹", "密钥", "神社"),
            card("女学生", "怪杰", "学校")]
    event = [day("LL", 3, "医院事故", "女学生")]
    yield "LL.R9+妹妹", script("LL", 3, [8, 9], base + [card("职员", "传谣人", "都市")], event), False
    yield "LL.无R9+妹妹", script("LL", 3, [8, 12], base + [card("职员", "传谣人", "都市")], event), True
    # 少女大危机另加的少女不能替代高贵的血族直接追加的关键人物。
    for holder, place, valid in [("AI", "都市", False), ("男学生", "学校", False),
                                 ("护士", "医院", True), ("神灵", "神社", True)]:
        cards = [card("医生", "吸血鬼", "医院"), card(holder, "关键人物", place, source="HSA.R5"),
                 card("女学生", "关键人物", "学校", source="HSA.R7"), card("职员", "传谣人", "都市")]
        yield "HSA.R5+R7+" + holder, script("HSA", 5, [7, 9], cards, **({"loop":1} if holder == "神灵" else {})), valid
    keyExtra = [card("护士", "吸血鬼", "医院"), card("医生", "关键人物", "医院", source="HSA.R5"),
                card("女学生", "关键人物", "学校", source="HSA.R7"), card("职员", "传谣人", "都市")]
    yield "HSA.R7独立", script("HSA", 5, [7, 9], keyExtra), True
    # 模仿犯属性是少年，应独立满足所复制槽的制作限制。
    cards = [card("医生", "吸血鬼", "医院"), card("女学生", "关键人物", "学校"),
             card("职员", "传谣人", "都市"), card("护士", "求爱者", "医院"),
             card("班长", "心上人", "学校"), card("模仿犯", None, "都市")]
    for target in ["女学生","医生","护士"]:
        yield "HSA.模仿" + target, script("HSA", 5, [9,10], cards, copy=target), target!="女学生"


def constraints():
    # 分别破坏单个约束。成对槽不受固定身份的当事人限制。
    holy = [card("女学生","关键人物","学校"),card("职员","传谣人","都市")]
    for m in ("BTX","BTX+"):
        yield m + " 少女", script(m,1,[6,11],holy), True
        yield m + " 男生", script(m,1,[6,11],[card("男学生","关键人物","学校"),holy[1]]), False
        yield m + " 复制", script(m,1,[6,11],holy+[card("模仿犯",None,"都市")],copy="女学生"), False
    for first,second in [("女学生","班长"),("男学生","班长"),("女学生","男学生")]:
        cards = [card(first,"关键人物","学校"),card(second,"因果残片","学校"),
                 card("职员","传谣人","都市"),card("医生","不安定因子","医院")]
        yield "LL 双少女 " + first + second, script("LL",1,[7,12],cards), "男学生" not in (first,second)
    cards = [card("职员","提线木偶","都市"),card("医生","叙述者","医院"),
             card("护士","平民","医院","杀人狂"),card("男学生","因果残片","学校"),
             card("女学生","布道者","学校"),card("班长","传谣人","学校")]
    yield "AHR 空面", script("AHR",5,[6,11],cards),True
    yield "AHR 漏背", script("AHR",5,[6,11],cards[:2]+[card("护士","平民","医院")]+cards[3:]),False
    for holder in ["女学生","男学生"]:
        entries = cards[:2]+[card(holder,"爱丽丝","学校"),card("班长","传谣人","学校","杀人狂"),
                            card("刑警","传谣人","都市")]
        yield "AHR 爱丽丝 " + holder, script("AHR",5,[9,11],entries),holder=="女学生"
    mz = [card("医生","忍者","医院"),card("护士","预言家","医院"),card("职员","不安定因子","都市")]
    for k in [3,8]:
        yield "MZ 自杀 " + str(k), script("MZ",2,[6,9],mz,[day("MZ",k,"自杀","医生")]),k==8
    mc = [card("医生","双胞胎","医院"),card("护士","侦探","医院"),card("职员","主谋","都市"),
          card("男学生","亲友","学校"),card("女学生","传谣人","学校"),card("班长","偏执狂","学校")]
    for n in [0,1,2]:
        events = [day("MC",4,"医院事故","医生"),dict(day("MC",9,"自杀","护士"),day=2)][:n]
        yield "MC 真实当事 " + str(n),dict(script("MC",5,[6,8],mc,events),days=2),n==1
    wm = [card("医生","祭品","医院"),card("护士","邪教徒","医院"),card("职员","巫师","都市"),
          card("男学生","无面者","学校"),card("女学生","传谣人","学校")]
    for actor in ["医生","护士"]:
        yield "WM 祭品 " + actor, script("WM",5,[8,9],wm,[day("WM",2,"医院事故",actor)]),actor=="医生"
    for role in ["杀人狂","平民","主谋"]:
        cast = [card("医生","主谋","医院"),card("职员","传谣人","都市"),card("局外人",role,"学校"),
                card("模仿犯",None,"都市")]
        yield "局外人及复制 " + role, script("FS",1,[6],cast,copy="局外人"),role=="杀人狂"


def production():
    cases = list(constraints())
    got = ask(*(dict(op="validate",config=c) for _,c,_ in cases))
    for (name,_,good),actual in zip(cases,got,strict=True):
        assert (actual == {"ok":True} if good else actual.get("error","").startswith("冲突 ")),(name,actual)
    print("F2",len(cases),"组固定、成对、复制、当事人与额外槽交叉")


def appearance():
    heroes = ["0","1","2"]
    cards = [card("临时工","主谋","都市"),card("男学生","传谣人","学校"),card("黑猫","平民","神社"),
             card("学者","平民","医院"),card("神灵","平民","神社"),card("转校生","平民","学校"),
             card("手下","平民",None)]
    c = dict(script("FS",1,[6],cards,day=1,loop=2),talk=1,loops=2,days=2)
    start = [pick(heroes,"leader",i=0),pick("J","area",z="神社")]
    force = [pick("J","choice",name="轮初强制",args=[kind]) for kind in ["友","不安","密"]]
    first = [force[0],end("J"),play("J",["不安+1","密谋+2","横向移动"],["临时工","都市","神社"]),
             play("0",["友好+2"],["临时工"]),play("1",["友好+1"],["学校"]),play("2",["友好+1"],["都市"]),
             end("J"),end("0"),end("J")]
    second = [play("J",["不安+1","密谋+1","横向移动"],["医院","学校","神社"]),
              play("1",["友好+1"],["医院"]),play("2",["友好+1"],["学校"]),play("0",["友好+1"],["都市"]),
              end("J"),end("1"),end("J"),pick("J","area",z="学校")]
    _,_,menu,firstBoard,_,mid,view,_,last = ask(dict(op="initialize",config=c),
        dict(op="expand",id=0,labels=start),dict(op="enabled",id=1),dict(op="state",id=1),
        dict(op="expand",id=1,labels=first),dict(op="state",id=2),dict(op="domain",id=2),
        dict(op="expand",id=2,labels=second),dict(op="state",id=3))
    assert menu["ok"]["labels"] == force and view["ok"]["discussion"] == heroes
    a,b,d = (q["ok"]["now"] for q in [firstBoard,mid,last])
    assert a["loop"] == 1 and a["day"] == 1 and a["tokens"] == []
    assert all(x not in dict(a["loc"]) for x in ["转校生","神灵","临时工？"])
    assert dict(a["roleMap"])["临时工"] == ["平民",None]
    assert dict(a["roleMap"])["临时工？"] == ["主谋",None]
    played = next(e["after"] for e in mid["ok"]["log"] if e["after"]["pc"] == "后手放置")
    assert dict(played["loc"])["转校生"] == "学校" and dict(played["loc"])["手下"] == "神社"
    assert len(played["tokens"]) == 2 and all(row in played["tokens"] for row in
        [[["学者","友"],1],[["神社","密"],1]])
    assert b["dead"] == ["临时工"] and dict(b["loc"])["临时工？"] == "都市" and b["day"] == 2
    assert d["loop"] == 2 and d["day"] == 1 and d["leader"] == "2" and not d["dead"]
    assert d["hasPrev"] and d["prevDead"] == ["临时工"] and not d["demands"] and not d["tokens"]
    assert dict(d["loc"])["神灵"] == "神社" and dict(d["loc"])["手下"] == "学校"
    assert all(x not in dict(d["loc"]) for x in ["临时工？","转校生"])
    assert a["zones"] == d["zones"]
    print("G5/G9",len(last["ok"]["log"]),"步学者、黑猫、神灵、转校生、临时工与手下跨轮")


def ahr(explicit, target):
    # 次元转换令当天槽 +1。复制者须另有一个事件，第二日医院事故因版图密谋为零，无后果。
    cards = [card("医生", "强迫症", "医院", source="AHR.R3" if explicit else None),
             card("职员", "提线木偶", "都市"), card("护士", "主谋", "医院"),
             card("男学生", "魔笛手", "学校", "布道者"), card("女学生", "传谣人", "学校")]
    events = [day("AHR", 6, "次元转换", "医生")]
    if target == "模仿犯":
        cards.append(card("模仿犯", None, "都市"))
        events.append(dict(day("AHR", 2, "医院事故", "模仿犯"), day=2))
        return dict(script("AHR", 3, [8,11], cards, events, copy="医生"), days=2)
    return script("AHR", 3, [8,11], cards, events)


def pick(owner, kind, **arg):
    return {"pick":dict(group=owner if isinstance(owner, list) else [owner], arg={kind:arg})}


def play(owner, cards, targets):
    return pick(owner, "play", cards=[[c, 1] for c in cards], targets=targets)


def end(owner):
    return pick(owner, "choice", name="结束", args=[])


def hand(target):
    first = [pick(["0","1","2"],"leader",i=0), end("J"),
            play("J",["不安+1","密谋+2","横向移动"],["医院",target,"神社"]),
            play("0",["友好+1"],["医院"]),play("1",["友好+1"],["学校"]),play("2",["友好+1"],["都市"]),
            end("J"), end("0"), end("J")]
    if target != "模仿犯":
        return first
    return first + [
        play("J",["不安+1","密谋+1","横向移动"],["医院","学校","神社"]),
        play("1",["友好+1"],["医院"]),play("2",["友好+1"],["学校"]),play("0",["友好+1"],["都市"]),
        end("J"), end("1"), end("J")]


def ask(*requests):
    exe = Path(__file__).resolve().parents[2] / ".lake/build/bin/algebra.exe"
    lines = "".join(json.dumps(r,ensure_ascii=False)+"\n" for r in requests)
    out = subprocess.check_output([exe], input=lines.encode("utf8"))
    return [json.loads(s) for s in out.splitlines()]


def hidden():
    # 固定背面位置，交换面值、配对关系，三位主人公各自的完整观察应保持不变。
    cards = [["不安+1", "密谋+2", "横向移动"], ["斜向移动", "禁止友好", "不安-1"]]
    variants = [(faces, list(row)) for faces in cards
                for row in permutations(["医院", "医生", "神社"])]
    requests = [dict(op="initialize", config=ahr(False, "医生"))]
    for i, (faces, positions) in enumerate(variants, 1):
        ls = hand("医生")[:2] + [play("J", faces, positions)]
        requests.append(dict(op="expand", id=0, labels=ls))
        requests.extend(dict(op="observe", id=i, seat=s) for s in ("J", "0", "1", "2"))
    _, *runs = ask(*requests)
    for i, (faces, positions) in enumerate(variants):
        run, author, *views = runs[i * 5:i * 5 + 5]
        assert "ok" in run and all("ok" in v for v in views)
        expected = [z for k, t in zip(faces, positions, strict=True) for z in [k, "1", t]]
        assert ["暗置", expected] in author["ok"]["messages"]
        assert all(v["ok"]["messages"][-1][1].count("背") == 3 for v in views)
        assert views == runs[2:5]
    print("F4/G6", len(variants), "种暗置的各主人公观察相同，剧作家获各自配对")


def ex_relay():
    # MZ.E2 和 UP主各放一张。两张均在小女孩身上，次日仅有同区女学生能受转。
    cards = [card("医生", "忍者", "医院"), card("职员", "不安定因子", "都市"),
             card("小女孩", "魔术师", "学校"), card("女学生", "永生者", "学校"),
             card("UP主", "平民", "远方")]
    c = dict(script("MZ", 2, [6, 8], cards, [day("MZ", 2, "伪装自杀", "小女孩")]), days=2)
    labels = [pick(["0","1","2"], "leader", i=0), end("J"),
              play("J", ["不安+1","密谋+1","横向移动"], ["小女孩","医院","神社"]),
              play("0", ["友好+2"], ["UP主"]), play("1", ["友好+1"], ["都市"]),
              play("2", ["友好+1"], ["神社"]), end("J"), end("0"),
              pick("J", "choice", name="强制", args=["J","小女孩",";"]), end("J"),
              play("J", ["不安+1","密谋+1","横向移动"], ["医院","都市","神社"]),
              play("1", ["友好+1"], ["UP主"]), play("2", ["友好+1"], ["医院"]),
              play("0", ["友好+1"], ["神社"]), end("J"),
              pick("1", "choice", name="友好", args=["UP主","1","学校","","小女孩"])]
    rest = pick("1", "choice", name="放弃", args=[])
    give = pick("1", "choice", name="转附", args=["女学生"])
    # 旧版第 93 步另有 [1,女学生]、[2,女学生] 两项，第 99 步私报带序号。
    legacy = [pick("1", "choice", name="转附", args=[n,"女学生"]) for n in ("1","2")]
    start, run, menu, before, moved, after, keep, stayed, *reports = ask(
        dict(op="initialize", config=c), dict(op="expand", id=0, labels=labels),
        dict(op="enabled", id=1), dict(op="state", id=1),
        dict(op="expand", id=1, labels=[give]), dict(op="state", id=2),
        dict(op="expand", id=1, labels=[rest]), dict(op="state", id=3),
        *(dict(op="observe", id=2, seat=s) for s in ("1","J","0","2")),
        *(dict(op="expand", id=1, labels=[label]) for label in legacy))
    assert all("ok" in r for r in [start, run, moved, keep])
    assert menu["ok"]["labels"] == [rest, give]
    assert before["ok"]["now"]["attached"] == stayed["ok"]["now"]["attached"] == ["小女孩"] * 2
    assert after["ok"]["now"]["attached"] == ["女学生","小女孩"]
    assert reports[0]["ok"]["messages"][-1] == ["选择", ["女学生"]]
    assert all(r["ok"]["messages"][-1][0] == "盘面" for r in reports[1:4])
    assert all("error" in r for r in reports[4:])
    print("F4/K2", len(before["ok"]["log"]), "步转附不选序号，", len(after["ok"]["log"]),
          "步仅转一张，放弃无变，原两条带序号标签均拒绝")


def duel():
    cards = [card("医生", "亲友", "医院"), card("职员", "主谋", "都市"),
             card("男学生", "传谣人", "学校"), card("小女孩", "平民", "学校"),
             card("手下", "平民", None)]
    c = dict(script("FS", 1, [5], cards, b=0), d=1)
    heroes = ["0", "1", "2"]
    labels = [pick(heroes, "leader", i=0), pick("J", "area", z="神社"),
              pick(heroes, "vote", giveUp=False), end("J"),
              play("J", ["不安+1", "密谋+2", "横向移动"], ["医院", "都市", "神社"]),
              play("0", ["友好+1"], ["小女孩"]), play("1", ["友好+1"], ["学校"]),
              play("2", ["友好+1"], ["都市"]), end("J"),
              pick("0", "choice", name="友好", args=["小女孩", "1", "学校", ""]),
              end("0"), end("J")]
    answers = [pick(heroes, "answer", key=[a["name"], "单"], role=a["role"]["front"])
               for a in cards]
    bad = pick(heroes, "answer", key=["医生", "单"], role="平民")
    _, run, state, _, right, _, wrong = ask(
        dict(op="initialize", config=c), dict(op="expand", id=0, labels=labels),
        dict(op="state", id=1), dict(op="expand", id=1, labels=answers), dict(op="outcome", id=2),
        dict(op="expand", id=1, labels=[bad]), dict(op="outcome", id=3))
    assert "ok" in run
    log = state["ok"]["log"]
    before, now = (item["after"] for item in log[-2:])
    assert before["pc"] == "决战准备" and now["pc"] == "答题"
    assert before["free"] == ["小女孩"] and now["free"] == []
    assert before["friendUses"] == now["friendUses"] and len(now["friendUses"]) == 1
    assert now["eligible"] == heroes and now["henchman"] == "神社"
    assert ["手下", "神社"] in now["loc"] and now["tokens"] == []
    assert [["都市", "密"], 2] in now["prevTokens"]
    assert right == {"ok": heroes} and wrong == {"ok": ["J"]}
    print("G5/G9", len(log), "步，清轮内修正，保留手下、资格、快照和已用记录", right, wrong)


def last_day():
    # 第一轮首次友好完成，密钥揭示。分别落在末日、非末日、最后一轮与非最后一轮。
    cards = [card("医生", "主谋", "医院"), card("护士", "魔女", "医院"),
             card("男学生", "监视者", "学校"), card("小女孩", "密钥", "学校"),
             card("女学生", "怪杰", "学校"), card("职员", "传谣人", "都市")]
    c = script("LL", 3, [8,12], cards, [day("LL", 3, "医院事故", "女学生")])
    labels = [pick(["0","1","2"], "leader", i=0), dict(draw=dict(order="BCA")), end("J"),
              play("J", ["不安+1","密谋+1","横向移动"], ["医院","学校","神社"]),
              play("0", ["友好+1"], ["小女孩"]), play("1", ["友好+1"], ["都市"]),
              play("2", ["友好+1"], ["神社"]), end("J"),
              pick("0", "choice", name="友好", args=["小女孩","1","学校",""]), end("0")]
    answers = [pick(["0","2"], "answer", key=[a["name"], "单"], role=a["role"]["front"])
               for a in cards]
    _, _, c_entry, _, c_win, _, normal, _, win, denied, repeated = ask(
        dict(op="initialize", config=c), dict(op="expand", id=0, labels=labels),
        dict(op="state", id=1),
        dict(op="expand", id=1, labels=[pick("1","choice",name="推理",args=["女学生"])]),
        dict(op="outcome", id=2),
        dict(op="expand", id=1, labels=[pick("1","choice",name="推理",args=["医生"])]),
        dict(op="state", id=3), dict(op="expand", id=3, labels=answers),
        dict(op="outcome", id=4),
        dict(op="expand", id=3, labels=[pick(["0","1","2"],"answer",key=["医生","单"],role="主谋")]),
        dict(op="expand", id=3, labels=answers[:1]*2))
    before, after = c_entry["ok"], normal["ok"]
    assert before["now"]["pc"] == "整组推理" and after["now"]["pc"] == "答题"
    assert before["now"]["eligible"] == after["now"]["eligible"] == ["0","2"]
    assert before["now"]["demands"] == ["主人公死亡"] and not before["now"]["keyDays"]
    msgs = [m["kind"] for e in before["log"] for m in e["messages"]]
    assert msgs.count("主人公死亡") == 1 and "资格" not in msgs
    assert before["log"][-1]["after"]["keyDusk"] == []
    assert c_win == {"ok":["1"]} and win == {"ok":["0","2"]}
    assert "error" in denied and "error" in repeated
    for days, loops, quota in [(2,1,1), (1,2,3)]:
        _, _, result, first, wrong = ask(
            dict(op="initialize", config=dict(c, days=days, loops=loops)),
            dict(op="expand", id=0, labels=labels + [end("J")]), dict(op="state", id=1),
            dict(op="page", id=1, offset=0, size=1),
            dict(op="expand", id=1, labels=[labels[3] if quota == 1 else
                                            play("J", ["不安+1"], ["医院"])]))
        now = result["ok"]["now"]
        assert (now["day"], now["loop"], now["pc"]) == (days, loops, "后手放置")
        assert now["keyDays"] == now["keyDusk"] == ([2] if days == 2 else [])
        assert now["leader"] == "1" and now["letters"] == ["B","C","A"] and not now["demands"]
        assert len(first["ok"][0]["pick"]["arg"]["play"]["cards"]) == quota and "error" in wrong
    print("G9/G11", len(before["log"]), "步末日密钥，C 正确独胜、错误后锁定两席，次日限一张、次轮三张")


def immediate():
    cards = [card("医生", "强迫症", "医院"), card("职员", "主谋", "都市"),
             card("男学生", "关键人物", "学校"), card("女学生", "杀手", "学校"),
             card("班长", "杀人狂", "学校")]
    c = dict(script("MC", 4, [10,11], cards, [day("MC", 11, "银色子弹", "医生")]),
             days=2, loops=2)
    labels = [pick(["0","1","2"],"leader",i=0), end("J"),
              play("J", ["不安+1","密谋+1","横向移动"], ["医院","学校","神社"]),
              play("0", ["友好+1"], ["学校"]), play("1", ["友好+1"], ["都市"]),
              play("2", ["友好+1"], ["神社"]), end("J"), end("0")]
    _, _, result, win, menu = ask(dict(op="initialize", config=c), dict(op="expand", id=0, labels=labels),
                                  dict(op="state", id=1), dict(op="outcome", id=1),
                                  dict(op="page", id=1, offset=0, size=1))
    now, log = result["ok"]["now"], result["ok"]["log"]
    assert now["demands"] == ["立即结束"] and now["leader"] == "0"
    assert now["loop"] == now["day"] == 1 and win == {"ok":["0","1","2"]} and menu == {"ok":[]}
    assert [e["after"]["pc"] for e in log[-5:-1]] == ["轮末","奖励","快照","分流"]
    assert not any(e["after"]["phase"] in ("8","9") for e in log)
    print("G9/G11", len(log), "步银色子弹立即结束，队长不换，轮末未失败，三席胜")


def check():
    failures=[]
    tests=list(casting())
    for (name,c,good),result in zip(tests,ask(*(dict(op="validate",config=c) for _,c,_ in tests)),strict=True):
        want={"ok":True} if good else {"error":"冲突 角色约束"}
        print(name,result)
        if result!=want:
            failures.append((name,want,result))
    for target in ["医生", "护士", "模仿犯"]:
        expected = None
        for explicit in (True,False):
            c=ahr(explicit,target)
            start, run, outcome, state, *views = ask(
                dict(op="initialize", config=c), dict(op="expand", id=0, labels=hand(target)),
                dict(op="outcome", id=1), dict(op="state", id=1),
                *(dict(op="observe", id=1, seat=s) for s in ("J", "0", "1", "2")))
            if "error" in run:
                print(start,run)
                raise AssertionError(run)
            want=["J"] if target=="医生" else ["0","1","2"]
            now=state["ok"]["now"]
            log = state["ok"]["log"]
            assert now["meter"] == 1 and [[target, "密"], 2] in now["tokens"]
            assert now["day"] == c["days"]
            assert all(v["ok"]["initial"]["secret"] is None for v in views[1:])
            assert all(v["ok"]["messages"] == [[m["kind"], m["args"]] for e in log
                       for m in e["messages"] if s in m["audience"]]
                       for v,s in zip(views, ["J","0","1","2"], strict=True))
            messages = [v["ok"]["messages"] for v in views]
            assert all(not any(k == "轮末失败依据" for k,_ in ms) for ms in messages[1:])
            observed = ([e["label"] for e in log], messages, now["pc"])
            if explicit:
                expected = observed
            elif expected != observed:
                failures.append(("来源省写改变观察或胜者",target))
            print("AHR.R3",target,explicit,len(log),now["meter"],now["tokens"],outcome,now["pc"])
            if outcome.get("ok")!=want:
                failures.append((target,explicit,want,outcome))
    assert not failures,failures
    production()
    appearance()
    hidden()
    ex_relay()
    duel()
    last_day()
    immediate()


if __name__=="__main__":
    check()
