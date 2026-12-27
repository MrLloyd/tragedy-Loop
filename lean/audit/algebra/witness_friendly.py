"""175 个 G7/K 项的独立见证。登记实际运行参数、预期、入口和定理的适用范围。"""
from link_friendly import abilities, links, traits
from sources import require


def witnesses(req):
    linked = links(req)
    out = {}
    cases = "tests/Friendly.lean#"
    run = "audit/algebra/review_abilities.py#"
    scenarios = "audit/algebra/ReviewScenarios.lean#"
    flow = "audit/algebra/review_flow.py#"
    full = "合法历史"
    local = "局部代入"
    samples = {
        "局外人": (full, run+"roster", "FS 额外配置关键人物，独立单题答对"),
        "模仿犯": (full, run+"roster", "传谣人复制单题，魔笛手表里复制各自保留两题"),
        "神灵": (full, run+"roster", "首轮未到指定轮，首轮在场集不含神灵，答题含神灵"),
        "转校生": (full, run+"roster", "首日候场，次日学校实际入场"),
        "临时工": (full, run+"roster", "初始实位平民，友一密二日末死，次日出现衍生卡"),
        "临时工？": (local, run+"roster tests/Events.lean#permuteSources",
                      "次日继承主谋，两卡同作当事时按各自实际所在地区分分量"),
        "手下": (full, flow+"duel", "J 选择神社，轮末复原仍在神社"),
        "妹妹": (local, flow+"casting", "LL 有无 R9 时为密钥的制作冲突相反"),
        "AI": (local, cases+"grants tests/CastingCases.py#fixtures", "拒绝制作平民，三枚不通过，含希绝四枚通过"),
        "大人物": (local, run+"roster "+cases+"grants", "制作指定医院，另代入实际医院领地都市取两个原点"),
        "从者": (local, "tests/Deal.lean#movement "+cases+"traits", "双对象跟随，扩展后代替童谣目标死亡"),
        "幻想": (local, "tests/Deal.lean#effects "+cases+"exZones", "版图友好牌与禁友，移除时收回附着"),
        "仙人": (local, cases+"grants "+run+"chorus", "医院虚位神社，实位从神社移至医院后复活加友二"),
        "UP主": (full, run+"chorus "+flow+"ex_relay", "首个事件日附少年，次日以学校为原点，转附或放弃"),
        "御神木": (full, run+"both_tree", "普通及傀儡无视时五、六阶段各向巫女移交一友"),
        "学者": (full, "audit/algebra/friendly_policy.py#exercise", "WM 轮初选友、发牌后达三，先清筹再调槽"),
        "黑猫": (full, run+"roster", "神社轮初密一，自杀发生仍存活且公告无现象"),
        "教主": (local, "tests/Events.lean#maxStages", "猎奇杀人和空想事件各取两遍，最长六段")
    }

    def put(k, row):
        require(k in linked and row[1] and row[2], "无此见证 " + k)
        if k in out:
            old, src, note = out[k]
            kind, sources, scene = row
            merged = " ".join(dict.fromkeys((src + " " + sources).split()))
            row = (old if kind == old else local, merged, note + "，" + scene)
        out[k] = row

    for line in traits.strip().splitlines():
        name, math, _, _ = line.split("|")
        put("K."+name+"/特性", samples[name])
        for k in math.split():
            put(k, samples[name])

    for line in abilities.strip().splitlines():
        number, math, _, effect = line.split("|")
        label, threshold = number.split()
        k = "K." + label[:-1] + "/能力" + label[-1]
        row = (local, cases+"domainCase "+cases+"instanceTest",
               label+"，阈值"+threshold[0]+("且跨方轮限" if "*" in threshold else "且分阶段计次")+
               "，枚举首段、阈下、已完成后与结算，"+effect)
        put(k, row)
        put(math, row)

    def group(section, ids, kind, src, note):
        for n in ids.split():
            put(f"{section}/{n}", (kind, src, note))

    def g(ids, kind, src, note):
        group("G7", ids, kind, src, note)

    def k(ids, kind, src, note):
        group("K4", ids, kind, src, note)

    g("52.1", "构造", "audit/algebra/link_friendly.py#clauses", "规则正文行号引用，无独立计算")
    g("52.2 52.3 52.5 55.1 57.3 70.5", full, run+"both_tree", "御神木由 J 强制移交一次，队长可再移交一次，不入拒绝")
    g("52.4 70.3", local, cases+"lock "+scenarios+"lockAndJoint", "LL 入口与第六次沟通检查，先有希望时不锁")
    g("54.1 57.1 57.2", full, run+"roster "+run+"chorus", "五任意选择 R6、六友好后返回、分阶段结束至答题")
    g("57.4 57.6", local, scenarios+"powers "+scenarios+"ninth "+cases+"domainCase",
      "按身份和时点逐项查询 J 域，阶段键、共享轮键独立核对")
    g("57.5", "定理", "Rules/ProgressRevisitReturn.lean#gift_drop Rules/ProgressRevisitAccounts.lean#accounts",
      "可达有效重返分普通动作、计次、拒绝和特性减秩，已用键不得再次消耗")
    g("57.7", full, run+"both_tree "+run+"chorus", "御神木强制一批，AI 指定多人同批死亡")
    g("59.1 61.1 62.1 64.1", local, cases+"grants "+cases+"domainCase",
      "AHR 双侧里世界，医生和上位存在绝望与希望，多个授权不重复")
    g("59.2 64.2 64.3", local, cases+"domainCase "+cases+"edges", "四十六项完整域与阈下反例，单位空参数和无可选对象")
    g("64.4 64.6", full, run+"chorus", "仙人声明时神社无尸卡，后到医院补选护士")
    g("64.5", full, "audit/algebra/friendly_policy.py#exercise "+run+"branches", "分别核对声明的四席投影、本人实参和 J 的手动回应")
    g("64.7 70.6", local, cases+"edges tests/EventsResources.lean#exercise", "无筹零结果仍完成，另验强制扣与移交竞争")
    g("66.1", local, cases+"edges "+cases+"delegate", "局外人、模仿犯、护士不可拒，成人内调免拒绝")
    g("67.1 68.1 70.1 70.2", full, run+"branches audit/algebra/friendly_policy.py#exercise",
      "同可见前缀下自动必拒和 J 主动拒绝，槽 29 后改选，核对截至 32 的真实槽及四席重放")
    g("70.4", local, cases+"instanceTest "+cases+"traits "+cases+"chorus", "全部 46 个完成项，另测提线木偶、爱丽丝、童谣和巫师")
    group("K2", "29.1", full, run+"chorus", "UP主制作远方，按附着学校卡使用友好")
    group("K2", "31.1", local, cases+"instanceTest "+cases+"inventory", "医生第二项取消住院患者禁行，患者没有独立友好")
    k("60.1 60.2", local, "tests/Deal.lean#movement "+cases+"domainCase", "仙人域含远方，直移按专属许可及禁行检查")
    k("60.3 60.4", local, cases+"grants "+cases+"domainCase", "大人物布道者原点有实位、领地两项，友好只揭示领地他人")
    k("60.5 60.6 60.7", full, run+"chorus "+flow+"ex_relay", "UP主从附着活人所在学校发动，次段只有同区第三人可选")
    k("60.8", local, cases+"domainCase", "同区含自己恰一次，幻想三目标乘四版图共十二项")
    k("61.1 61.2 61.3 61.4 61.5", local, cases+"delegate "+cases+"edges "+cases+"chorus",
      "妹妹无成人不可自递归，刑警无事件只记外层，医生和媒体人内调独立完成")
    k("61.6 61.7", local, cases+"domainCase "+cases+"grants", "医生友二、上位存在友一时 J 特许，跨方轮限仅后者共享")
    k("61.8", local, cases+"edges "+run+"chorus", "AI 选公开假名无对应仍完成，另验 AHR 嵌套无发生")
    k("67.1 67.2 67.3 67.4", "构造", "audit/algebra/link_friendly.py#links tests/Friendly.lean#inventory",
      "官方清单、项数和民间排除的编目说明，静态清单交集检查")
    group("K5", "74.1 75.1 76.1 77.1", full, run+"roster",
          "未登场、额外槽、原配和复制按制作卡作答，另验模仿犯复制表里两键")
    require(set(out) == set(linked), "见证差异 " + str(set(linked)^set(out)))
    return out
