"""从九配置条文、共式和项目裁定登记各作用域的实参。只供核验，不供规则程序读取。"""
from collections import Counter
from pathlib import Path
import json
import re
from sources import require

modules = "FS BTX BTX+ MZ MC HSA WM AHR LL".split()
titles = "First Steps|Basic Tragedy X|Basic Tragedy X Plus|Midnight Zone|Mystery Circle|Haunted Stage Again|Weird Mythology|Another Horizon Revised|Last Liar".split("|")
scopes = dict(zip(modules, titles, strict=True))

# 逐列列出直接引用，按被引配置解析局部号。缺号是独立条目。
ref_rows = """
BTX.R FS 11=6
BTX.I FS 2=1 3=2 4=3 5=4 8=6 9=7 11=8
BTX.E FS 1=1 2=2 3=3 4=4 5=5 7=6 8=7
BTX+.R BTX 1=1 2=2 3=3 4=4 5=5 6=6 7=7 8=8 9=9 10=10 11=11 12=12
BTX+.I BTX 1=1 2=2 3=3 4=4 5=5 7=6 8=7 9=8 10=9 11=10 12=11 13=12
BTX+.E BTX 1=1 2=2 3=3 5=4 7=5 8=6 9=7 10=8 11=9
MZ.R BTX 4=4
MZ.I BTX 1=1 2=2 3=3 4=4 5=5
MZ.I FS 8=6 10=8
MZ.E FS 1=1 4=2 5=3 8=5 10=6
MC.I FS 1=1 2=2 3=3 6=4 12=6 13=7
MC.I MZ 8=6
MC.E MZ 1=1 2=2 4=4 9=8 10=10
HSA.I FS 2=3 3=4 4=7 6=6
HSA.I BTX 5=6 8=10 13=12
HSA.E FS 1=1 3=3
HSA.E BTX 11=9
WM.R BTX 2=2
WM.R FS 9=6
WM.I FS 1=3 3=4 7=6 9=1 12=8
WM.I MC 2=5
WM.I BTX 6=7 13=12
WM.I MZ 8=9
WM.E FS 1=1 2=2 4=3
WM.E MZ 6=6
WM.E HSA 9=10
WM.E BTX 10=9
AHR.R BTX+ 11=13
AHR.I FS 1=1 2=3 3=4 9=6
AHR.I BTX+ 5=6
AHR.I MZ 7=6
AHR.E FS 1=6 2=2
AHR.E BTX+ 8=6
LL.R BTX 3=2
LL.R MZ 7=6
LL.R BTX+ 12=13
LL.I BTX 1=1 12=12
LL.I FS 2=1 3=3 4=4 8=6 9=7
LL.I BTX+ 5=6
LL.E FS 1=1 3=2 4=3 6=4 9=6
LL.E BTX+ 5=4 7=6
LL.E MZ 8=9
LL.E AHR 10=10
"""

def references():
    edges = {}
    for row in ref_rows.strip().splitlines():
        first, scope, *pairs = row.split()
        for pair in pairs:
            i, j = pair.split("=")
            require(first+i not in edges, "引用重复 "+first+i)
            edges[first+i] = scope+"."+first[-1]+j
    require(len(edges) == 130, "分句引用")
    return edges


def chain(name):
    edges = references()
    out = [name]
    while out[-1] in edges:
        k = edges[out[-1]]
        require(k not in out, "循环引用 "+name)
        out.append(k)
    return out


# 每个分号分开一条卡面能力。表达名紧随参数摘要。共式按真实阶段和实际持有者展开。
# J5/J9 为剧作家两次任意阶段。末判和强制项读取的条件各自独立。
rule_rows = """
FS.R1 制作主谋初区密≥2 末
FS.R2 学校密≥2 末
FS.R5 制作追加暴徒数 F2.槽 F2.附参
FS.R6 任选版图加密1，轮限1 J5
BTX.R1 关键人物须少女 制作;活关键人物密≥2 末
BTX.R2 制作魔女初区密≥2 末
BTX.R3 真实蝴蝶效应于本轮发生 七事件 末
BTX.R4 神社密≥2 末
BTX.R6 复原在场且前轮有效友>0加不安2 轮初强制 轮初提交
BTX.R8 不安≥3的活平民派生杀人狂 F9 G8.通过 G7.公开
BTX+.R13 偶轮授绝、最终轮授希，可同发 授
MZ.R1 取上轮死亡且现存活者，R11共享一次 轮初强制 轮初附身提交;附EX转关键人物，脱附重算 G4.死时要求 G7.公开 G7.无视
MZ.R2 忍者须男性 制作;在场忍者或其尸密≥2 末
MZ.R3 轮内所报身份含主谋、不安定因子、魔术师之一 末
MZ.R6 选活不安定因子实际所在版图加密1，轮限1 J5
MZ.R7 禁友兼禁移 G6.移动
MZ.R8 生者≤6 末
MZ.R9 须有真实自杀 日历;活预言家使平民门槛−1 过
MZ.R11 取上轮死亡且现存活者，R1共享一次 轮初强制 轮初附身提交
MC.R1 槽≥3 末
MC.R2 槽≤1 末
MC.R3 连续杀人及自杀不安并计密 过
MC.R5 学校密≥轮号−1 末
MC.R10 生者不安总数≥12 末
MC.R12 上轮末槽≤2则开轮升1 轮初强制
HSA.R1 平民、胆小鬼、纸老虎及密尸视为丧尸 F9 J9 G7.公开
HSA.R3 鬼魂初区有对应版图才诅咒 轮初任意;地缚无目标可主死 HSA.地缚积 九参数 J9
HSA.R5 追加吸血鬼与关键人物异性 制作
HSA.R7 追加关键人物为少女 制作
HSA.R9 无视友好者实际所在版图加密1，日1轮2 J5
HSA.R12 魔女初区有对应版图才诅咒 轮初任意
WM.R1 活人中密≥1的至少5人 末
WM.R3 尸数≥槽 末
WM.R4 神社密≥槽 末
WM.R5 轮内曾有升槽边 末
WM.R10 偏执狂得关键人物能力 G4.死时要求
WM.R11 轮初槽≥2替换本轮Y失败条件 轮初强制 末;情报商必出场及替换Y附参 F2.附参 制作
AHR.R1 本轮真实遗言或遗失物 末
AHR.R3 直接追加的强迫症卡在场或为尸且密+槽≥3 末
AHR.R4 表世界 末
AHR.R5 尸数≥min(轮号,3) 末
AHR.R6 无视改傀儡 五任意 G7.无视
AHR.R9 爱丽丝须少女 制作
AHR.R10 里世界、实物种数≥2的活平民或因果残片派生杀人狂 F9 G7.公开
AHR.R12 槽≥3可主死 J9
LL.R1 关键人物与因果残片须少女 制作;活关键人物密≥2 末
LL.R2 神社有效密≥2可主死 J9;版图判密用同区生者实绝减实希并下截0 G2.版图密谋 G10.阈值 末 G3.死亡来源 J5
LL.R4 本轮真实遗言或代行者 末;最终日活监视者实物≤1可主死 J9
LL.R5 含尸关键人物带希望则压制背叛 LL.当前背叛 LL.背叛;最终决战冻结资格 LL.资格 决战准备
LL.R8 C先整组推理 整组推理 LL.推理判定 LL.推理胜者
LL.R9 密钥获无视，否则按未出现身份追加 制作 F2.槽 G7.无视
LL.R10 A在九阶段死亡标志≥5时锁胜 LL.验锁 交替 G3.死亡标志
LL.R11 B在六阶段沟通标志≥6时锁胜 LL.验锁 五任意 友好发动
"""
role_rows = """
主谋 同区人或自身版图加密1 J5
亲友 死亡则失败并告身份 末;本局已公开且开轮在场则加友1 轮末 轮初强制
传谣人 同区人加不安1 J5
关键人物 角色死亡即失败 G4.死时要求
杀人狂 同区其他人恰1则杀之 F9
杀手 同区关键人物密≥2可杀 J9;自密≥4可主死 J9
邪教徒 同区选择无效目标 G6.邪教 G6.邪教标签 邪教
不安定因子 学校有效密≥2获传谣人 J5;都市有效密≥2获关键人物 G3.死亡来源 G4.死时要求
心上人 求爱者死亡后自身活则加不安6 G4.死时增
时间旅者 忽略禁友 G6.增加 G6.减少;最终日自身友≤2可败 J9
求爱者 心上人死亡后自身活则加不安6 G4.死时增;自密≥1且不安≥3可主死 J9
因果残片 上轮死则授绝 授;上轮活且友≥2授希 授
强迫症 必为当事人 日历;事件强制 过
忍者 同区人密≥2可杀 J9;活忍者被揭示时按制作域由J代报 忍者替换 G8.自白/1
预言家 禁J放牌 G6.落点;禁止同区其他当事人事件 过
魔术师 同区人不安≥1移至邻区，共轮限1 J5;死亡时清空自身实不安 MZ.I13/死时
侦探 不可为当事人 日历;槽0同区强制发生 过 七事件
偏执狂 自身加密或不安1 J5
双胞胎 必为当事人 日历;效果位置对角投影 G8.虚位 七事件
心理医生 槽≥1则同区他人减不安1 F5
愚者 必为当事人 日历;事件完整结算后清当事卡实不安 七完成后 七愚者
投毒者 槽≥2则同区一人死，轮限 F9;槽≥4主死 F9
丧尸 比非丧尸多且有活人的版图杀1人，共日限1 F9;丧尸尸体移至邻区，共日限1 J9
吸血鬼 只引杀手第一项 J9;初区尸数≥2可主死 J9
梦魇 同区任意一人死 J9;全尸密合计≥3可主死 J9
狼人 当日发生疯狂之夜可主死 J9;禁J放牌 G6.落点
纸老虎 不安≥2失不死得必定无视 G3.死亡重数 G7.无视
胆小鬼 不安≥2移邻区 F5
鬼魂 尸体为现区或初区活人加不安1 F5
巫师 死亡则败 末;友好完成后存活则揭示且队长可升槽 完成 友好巫师升槽 妹妹外层巫师升槽
无面者 槽≤1得传谣人 J5;槽≥2得深潜者 J5 WM.I9/槽 G4.死时揭示表
深潜者 只引主谋第一项 J5;死亡揭示并升槽1 G4.死时揭示表 WM.I9/槽 WM.I9/上升
目击者 不安≥4时自死且升槽1 F9 G9.强制槽
祭品 自密和不安各≥2可杀全员及主人公 J9;判定并计密 过;必为当事人 日历
叙述者 槽≥1同区不同他人之间转移1实物 J5;上轮末槽≥3授希望 授
布道者 同区人加友1 J5;死时给同区活人加绝再可世界移动 AHR.I6/选择 G4.死时增
提线木偶 完成后存活且种数≥2则自死与世界移动同批 完成 G7.完成死亡
次元旅者 忽略禁友 G6.增加 G6.减少;最终日自身种数≤2可主死 J9
爱丽丝 死亡则败 末;友好完成后存活且槽≥1则同区其他人加希1，轮限 完成 G7.完成增加
童谣 完成后杀友好指定的仍活目标 七段 转附 复活尾 完成 G7.完成死亡;同区人加友或不安1，轮限 J5;自身种数≥4可主死 J9
魔笛手 槽≥2同区人死，轮限 F9;可选同区尸加密1，随后全尸密≥3主死 J9 余段复核 尸密 尸密提交
密钥 死时或友好完成后仍活则揭示 G4.死时揭示表 完成;前两轮揭示登记次日限牌与主死 LL.I6/次日限牌 LL.I6/日末到期 G9.日末主死
怪杰 天数为3倍数得传谣人、主谋、杀人狂 J5 F9;必为当事人 日历
监视者 同区当事人实绝≥1强制事件 过
网络名流 死时同初区其他活人加不安1 G4.死时增;完成后仍活同初区其他活人各加友和不安1，每卡轮限 完成 G7.完成增加
"""

event_rows = """
不安扩散 任一活人不安2，再另一人密1
医院事故 医院密≥1全区活人死 G10.在区 G10.区域;医院密≥2主死 G10.阈值 G10.区域
失踪 当事人移动到版图，再向当前所在版图放密1
散播 任一活人减友2，再另一人加友2
自杀 当事人死亡
谋杀 同区他人死
远距离杀人 任意密≥2活人死
蝴蝶效应 同区人选友、不安、密之一加1
邪气污染 神社密2
希望之光 友好判定，队长选活人加希1 过
绝望之暗 J选活人加绝1
伪装自杀 当事人附EX;本轮禁主人公向附EX卡放牌 G6.落点
伪造事件 初区版图密≥2主死;公开名任选，真实名不变 日历 七事件 七调用
暴乱 都市密≥1该区全死;学校密≥1该区全死，与都市同批
破局 队长选活人或版图减密2
自白 公开当事人名与身份，活忍者有替名权
连续杀人 同区他人死;同名事件可重复同一当事人 日历
阴谋活动 密判，调用连续杀人或失踪 过 G8.单轨 G8.余段
前兆 门槛−1，同区人不安1 过
可疑信件 同区人移动版图，实际跨版图则次日禁移 换日 G2.移位
封锁 当事版图封锁至第3日，调用无效 换日 G2.移位
恐怖袭击 都市密≥1全区活人死 G10.在区 G10.区域;都市密≥2主死 G10.阈值 G10.区域
猎奇杀人 门槛+1，槽+2，依次同区他人死、不安2、另一人密1 过 七事件
银色子弹 不增槽，调用或发生的所属阶段结束时结束本轮 七事件 六友好 事件尾
亵渎杀人 同区他人死或当事人版图密1
孤守 同区他人各移至另一版图，重合目标同地 G2.相容 七段
死者默示录 群众2，该版图活人全死 七事件;随后该版图尸数≥5主死
污秽溢出 群众2，活人不安2，再任选版图密1 七事件
疯狂之夜 群众0，真发生时丧尸≥6则当日回合结束阶段主死 七事件 F9
言灵诅咒 当事人附诅咒
诅咒活化 群众1，该版图加诅咒 七事件
送葬 门槛−1，队长选活人死 过
发现 槽+1
廷达罗斯之嗅 密判，本轮后来发生其他事件的阶段尾主死 过 事件尾
灭绝之火 真实首次则全体活人及主人公死 七事件
疯狂杀人 同区一人死，可选自身
集体自杀 当事人密≥1则同区活人全死
冲动杀人 门槛−1，同区他人死 过
奇点 表且真实首次主死 七事件;否则世界移动;另里且初区密≥1主死
次元断层 可世界移动，随后当事人实物种数≥3主死
次元歪曲 可世界移动且一活人不安2，再另一人友2
次元转换 存活强制事件，世界移动 过
空想事件 密判，调用冲动杀人、次元歪曲、遗失物之一 过 G8.单轨 G8.余段
遗失物 同区人密1，再移动当事人至版图
遗言 当事人死且下轮授希望 授
隙间的阳光 队长选活人加希1
代行者 J选主人公，再由所选席指定活人死
骤变 初区有效密≥2主死;≤1该版图加密2
"""
two = set("不安扩散 失踪 散播 可疑信件 死者默示录 污秽溢出 次元断层 次元歪曲 遗失物 代行者".split())


def width(title):
    return 3 if title == "猎奇杀人" else 2 if title in two else 1


short = {
    "制作": "F2.角色 F2.获配", "日历": "F2.日历 F2.角色",
    "末": "G9.轮末依据 轮末", "授": "G6.授予 G6.发牌 G6.发牌消息",
    "J5": "五任意 G12.J任意 G12.声明 任意提交 任意完成",
    "J9": "九任意 G12.J任意 G12.声明 任意提交 任意完成",
    "F5": "G12.五强制 五强制 五提交", "F9": "G9.强制积 G9.强制请求 九参数 九强制提交",
    "过": "G8.通过 G8.当事域", "完成": "友好完成 妹妹外层完成",
}


def unique_paths(items):
    return " ".join(dict.fromkeys(" ".join(items).split()))


def parse(rows):
    result = {}
    for row in rows.strip().splitlines():
        name, rules = row.split(" ", 1)
        require(name not in result, "条文重复 "+name)
        result[name] = [r.split(" ", 1) if " " in r else [r, ""] for r in rules.split(";")]
    return result


def entries(req):
    rules, roles, events = map(parse, (rule_rows, role_rows, event_rows))
    expected = {"R": 103, "I": 110, "E": 93}
    names = {}
    by_scope = {}
    table = {}
    catalog = Path("../docs/math/coverage/catalog.md").read_text("utf8")
    listed = re.findall(r"^\|([A-Z+]+\.[RIE]\d+)\|([^|]+)\|\[([a-z0-9]{16})\]\(\.\./\.\./\.\./facts/data/([a-z]+)/", catalog, re.M)
    for key, title, uid, directory in listed:
        scope, id_ = key.split(".")
        kind = id_[0]
        require(key not in names, "条目号重复 "+key)
        names[key] = title
        uid2, *meta = json.loads(req[key][2])
        require(uid2 == uid and title == meta[int(kind == "R")], "清单错位 "+key)
        fact = json.loads(Path("..", req[key][3]).read_bytes())
        require(fact["title"] == title and fact["scope"] == scopes[scope], "作用域错位 "+key)
        by_scope.setdefault(directory, []).append(uid)
        if kind == "R":
            actual = rules.get(chain(key)[-1], [])
        if kind == "I":
            actual = roles.get(title, [])
        if kind == "E":
            actual = events[title]
        base = "F1.规则 F2.槽" if kind == "R" else "F1.身份 F2.获配" if kind == "I" else "F1.事件 G8.段列 G8.分量 七提交"
        if kind == "E":
            base += " " + " ".join(f"G8.{title}/{i+1}" for i in range(width(title)))
        if title == "永生者":
            base += " G3.死亡重数"
        code = key + ("/能力" if kind == "I" else "/效果")
        clauses = {code+str(i+1) for i in range(len(actual))}
        require(clauses == {k for k in req if k.startswith(code)}, "分句错位 "+key)
        fields = fact["fields"]
        parts = fields.get("abilities", []) if kind == "I" else [
            x for x in re.split("[。\\n]", fields.get("effect", "")) if x]
        frozen = [req[code+str(i+1)][2] for i in range(len(actual))]
        require(parts == ([json.loads(v) for v in frozen] if kind == "I" else frozen), "原文分句 "+key)
        table[key] = (base, actual)
    require(Counter(k.split(".")[1][0] for k in names) == expected, "RIE 基数")
    for directory, ids in by_scope.items():
        facts = [json.loads(p.read_bytes()) for p in Path("../facts/data", directory).glob("*.json")]
        all_ids = {f["id"] for f in facts if f["scope"] in scopes.values()}
        require(len(ids) == len(set(ids)) and set(ids) == all_ids, "事实集差异 "+directory)
    return names, table


def table_links(req):
    names, table = entries(req)
    out = {}
    ref = references()
    require({k.removesuffix("/引式"): v[3] for k,v in req.items() if v[0] == "引用"} == ref, "直接引用漂移")
    for key, (base, actual) in table.items():
        title = names[key]
        scope, item = key.split(".")
        parts = []
        for i, (note, roots) in enumerate(actual):
            path = key + ("/能力" if item[0] == "I" else "/效果") + str(i+1)
            full = unique_paths([base] + [short.get(k, k) for k in roots.split()])
            out[path] = full, title+"，"+note
            parts.append(full)
        if key in ref:
            use = parts[:1] if key in ("HSA.I4", "WM.I9", "MZ.E10", "MC.E10") else parts
            line = " → ".join(chain(key))
            only = "，仅第一分句" if len(use) < len(parts) else ""
            if key in {"AHR.I5", "LL.I5"}:
                only = "，仅授牌"
            if key == "AHR.E1":
                only = "，仅杀人，门槛另计算"
            require(req[key+"/引式"][2] == line, "引用链漂移 "+key)
            out[key+"/引式"] = unique_paths([base]+use), line+only+"，使用"+scope+"当局持有者与冻结盘"
    return names, table, out


# 冻结数学稿的行号及分句。大段合写多个条目时展开为相同配置下逐个编号的并集。
# 每一列的序号按冻结版本，修订仍保留原键。
sections = {
    "记法与共同证明": {
        7: ["G5.生者 G12.J任意", "G2.移位 G12.J任意", "G2.版图密谋 G8.通过 G7.参数", "G3.收支",
            "G12.J任意 G8.骤变/1", "七段 五任意 六友好", "五任意 九任意 轮初任意 邪教 五强制 九强制",
            "末 G3.要求 G3.主死", "G7.可声明 G12.J任意", "G5.生者 G12.J任意",
            "G3.死亡来源 G4.死时触发", "G8.当事域 G9.轮末依据", "发布 七返回 七完成后"],
        9: ["G8.通过", "G10.阈值", "G7.可声明 G12.J任意 G9.强制积",
            "G2.相容 G8.组合 七提交", "七返回 七续 七完成后", "G8.分量 G12.J任意", "F2.Valid"],
    },
    "FS": {13: ["R1", "R2", "R3 R4", "R5", "R6", "F2.选择"]},
    "BTX": {
        43: ["R1", "R2", "R3", "R4", "R5", "R6", "R7", "R8", "R9 R10 R11 R12"],
        47: ["I2 I3 I4 I5 I8 I9 I11"],
        56: ["E1 E2 E3 E4 E5 E6 E7 E8 E9", None, "R3 七事件", "R3 七调用",
             "E7 I7 G3.死亡重数 G8.无现象", "E9 G3.收支"],
    },
    "BTX+": {
        60: ["F1.规则 F1.事件 F1.身份"]*2 + ["R13 I6 E4 E6", "F1.规则 F1.事件 F1.身份", "R13", "F2.槽"],
        64: [" ".join("R"+str(i) for i in range(1,13))],
        65: ["R13"], 66: ["I1 I2 I3 I4 I5 I7 I8 I9 I10 I11 I12 I13"],
        67: ["I6 F2.槽 G9.判定"], 68: ["E1 E2 E3 E5 E7 E8 E9 E10 E11"], 69: ["E4"], 70: ["E6"],
    },
    "MZ": {
        77: ["G5.清附着 轮初附身提交 七提交", "G5.清附着 七提交", "R1 R11", "R1 R11",
             "R1", "R1 I3", "R2", "R3", "R4", "R5", "R6", "R7", "R8", "R9", "R10 R12"],
        79: ["I1 I2 I3 I4 I5","I6","I7","I7","I8","I9","I10","I11","I12","I13","I13"],
        85: ["E1 E4 E5 E8"],
    },
    "MC": {
        98: ["G5.复槽", "七事件", " ".join("R"+str(i) for i in range(1,13))],
        102: ["I1 I2 I3 I6 I8 I12 I13"], 114: ["E1 E2 E4 E9 E10"],
    },
    "HSA": {
        127: ["R1 J9", "R1 F9 七事件", "R1", "友好复活提交 G3.收支", "友好复活提交",
              "G7.公开", "R2 R4 R6 R8 R10 R11", "R3", "R5 R7", "R9", "R12"],
        131: ["I1 F9", "I1 J9", "I1", "I1", "I1 F9", "I1 J9", "I1 G3.收支", "I1 G2.移位"],
        132: ["I2 I3 I5 I6 I8 I13"], 144: ["E1 E3 E11"],
        154: ["七提交 轮初任意", "HSA.地缚积 HSA.原宿主", "HSA.地缚积", "HSA.地缚积",
              "九附身提交 HSA.原宿主", "HSA.取下 九取下", "HSA.取下", "HSA.取下",
              "HSA.原宿主 HSA.取下", "九附身续 九附身尾", "转附 异界提交"],
    },
    "WM": {
        162: ["G5.初槽 G5.复槽", "拒绝判定", "日初", "奖励", "G6.发牌 G6.增加 G6.减少",
              "G9.日末主死 九任意 日末提交 WM.发狂条件 G11.轮末分流", "WM.发狂条件 轮末",
              "R1","R2","R3","R4","R5","R6 R7 R8 R9 R10 R11 R12"],
        166: ["I1 I2 I3 I6 I7 I8 I12 I13"],
        171: ["I11", "I11"], 175: ["E1 E2 E4 E6 E9 E10","E3","E5","E7","E8","E11"],
    },
    "AHR": {
        182: ["G5.复槽 九日槽", "F2.f₀ G7.公开", "G6.发牌 G7.可声明 过", "G7.参数 过",
              "五任意 G7.无视 拒绝判定", "G7.可声明 完成", "G3.死亡重数 G7.无视"],
        184: ["R1","R2","R3","R4","R5","R6","R7 R8","R9","R10","R11","R12",
              "R4 R6 R7 R8 R9 R10 R11 R12 F2.槽"],
        188: ["I1 I2 I3 I5 I7 I9"],
        201: ["换日", "完成 七提交", "完成", "九日槽 九参数", "九日槽 换日", "学者调槽"],
        217: ["E7 E9 G8.单轨", None, "E3 七事件", "E3 七调用", "E6 过"],
        221: ["G6.发牌", "授", "授 G6.回收 G6.增加", "G6.增加 G6.减少", "G6.发牌"],
        223: ["九日槽", "九日槽 换日", "完成", "I8 I11 I12", "完成 妹妹内调", "I8 I11 I12",
              "完成", "完成 G7.完成增加 G7.完成死亡", "完成 九日槽", "完成 任意步尾", "完成 发布", "I11"],
    },
    "LL": {
        228: ["F2.范围 商议 答题 整组推理", "字母 LL.双射 LL.字母消息"],
        239: ["LL.背叛", "LL.当前背叛", "LL.验锁", "LL.资格", "决战准备 LL.资格",
              "R8 F9.开关", "LL.资格 答题 G9.胜者", "R8", "R8 LL.推理消息", "决战准备 G9.资格消息",
              "字母 LL.推理消息", "R5 LL.资格"],
        258: ["I1 I2 I3 I4 I5 I8 I9 I12"],
        264: ["E1 E3 E4 E5 E6 E7 E8 E9 E10", "E2", "E11", "E11", "R2 E11"],
        266: ["G3.死亡标志"], 267: ["友好发动"], 268: ["R10"], 269: ["R11"], 270: ["LL.验锁"],
        272: ["LL.验锁 G3.死亡标志 友好发动", "LL.验锁", "LL.验锁", "R10 G4.死时要求",
              "R11 友好发动", "R5 LL.验锁", "G3.死亡标志 友好发动", None, "R8 G9.胜者",
              "R5 G9.胜者", "R11 五任意", "I6", "I11"],
    },
    "G8": {
        77: ["七事件", "七事件 事件尾", "七事件", "七事件", "G8.当事域"],
        79: ["过"], 81: ["过", "过", "过", "过 七事件"], 82: ["过"]*6+["七调用"],
        83: ["过"]*4,
        85: ["七事件 事件尾", "七事件", "七事件", "七事件 七段 七提交", "七事件", "七事件 七调用"],
        87: ["G8.段列 G8.分量", "七事件", "七事件 七段 七完成后", "七事件 G8.段列",
             "七段 G8.组合", "G8.谋杀/1 G8.散播/2", "G8.不安扩散/2 G8.散播/2", "G8.组合 G8.分量",
             "七虚位 G8.虚位 G8.位置", "G8.变化", "G8.变化", "G8.变化 G8.封锁/1",
             "G8.变化", "G8.变化 七返回", "七事件 G8.变化", "G8.无现象 七现象",
             "七返回 七续", "七完成后 七愚者", "事件尾 事件步尾 进入交替"],
        89: ["七调用 七返回", "G8.单轨 G8.余段 七返回", "G7.可声明 七调用", "七调用",
             "七段 G8.封锁/1", "七返回 友好续成 完成"],
    },
    "G10": {
        95: ["G8.医院事故/1 G10.实参 G10.阈值 G10.在区", "G10.区域", "七事件", "七事件", "七调用"],
        97: ["G10.在区 G10.区域"], 98: ["G10.区域"], 99: ["G3.主死 G3.死亡重数"],
        101: ["七提交 G3.护余 G3.死亡集 G3.要求", "G3.死亡标志", "发布 七提交",
              "G4.死时触发 七返回 七完成后", "G8.无现象", "七步尾 事件步尾", "七段 七提交 七死时"],
    },
}

# 段号 -> 当前配置的条目号。分句排列不同的以整条实装路径为共同校核域。
for group, start, part, numbers in [
    ("FS",17,"I", range(1,9)), ("FS",30,"E",range(1,8)),
    ("BTX",48,"I",[1,6,7,10,12]), ("MZ",86,"E",[2,3,6,7,9,10,11]),
    ("MC",103,"I",[4,5,7,9,10,11]), ("MC",115,"E",[3,5,6,7,8,11]),
    ("HSA",133,"I",[4,7,9,10,11,12]), ("HSA",145,"E",[2,4,5,6,7,8,9,10]),
    ("WM",167,"I",[4,5,9,10]), ("AHR",189,"I",[4,6,8,10,11,12,13]),
    ("AHR",205,"E",range(1,12)), ("LL",243,"R",range(1,13)), ("LL",259,"I",[6,7,10,11])
]:
    for i, num in enumerate(numbers, start):
        count = 3 if (group,i) == ("AHR",194) else 2 if i in {
            18,23,48,50,51,105,108,133,134,135,167,169,189,190,192,193,195,207,243,244,246,251,259,260,262} else 1
        require(i not in sections[group], "重复行 "+group+str(i))
        sections[group][i] = [part+str(num)]*count
for i in range(232,238):
    sections["LL"][i] = ["LL.双射 LL.分配 LL.字母消息 字母"]


def links(req):
    names, table, out = table_links(req)
    for mod, rows in sections.items():
        for line, clauses in rows.items():
            for i, spec in enumerate(clauses, 1):
                if spec is None:
                    continue
                key = f"{mod}/{line}.{i}"
                require(key in req and key not in out, "未定位 "+key)
                paths = []
                for token in spec.split():
                    if re.fullmatch("[RIE][0-9]+", token):
                        target = mod+"."+token
                        paths.append(table[target][0])
                        paths += [v[0] for k,v in out.items() if k.startswith(target+"/")]
                    else:
                        paths.append(short.get(token, token))
                note = req[key][2].strip("|")
                if key == "MC/120.1":
                    note = "该阶段结束时，实际发生为第七阶段，AI 调用为第六阶段。冻结稿只写事件阶段"
                elif key == "MZ/79.4":
                    note = "活忍者可报制作表内非平民身份名或本名，死卡不替换，不取临时身份"
                out[key] = unique_paths(paths), note
    out.update({
        "D": ("F9.开关 F9.缺开关 G11.轮末分流", "前八配置传决战开关，LL 缺省"),
        "Q1": ("G9.题键 G9.余题 G9.身份域", "制作名单计临时工一次，排除衍生卡"),
        "Q2": ("HSA.原宿主 HSA.取下 九取下", "杀害后取宿主当前版图，无版图回库存"),
        "Q3": ("G2.相容 G8.组合 七段 七提交", "同卡同地，重复来源同批，移动后跟随"),
        "+配": ("F2.槽 F2.获配 F2.缺附参 F2.附参 F2.f₀ G5.初始身份 G5.重装 G6.授予 G9.判定", "仅 BTX+ 可由平民转换实际因果残片，制作与初态使用转换身份，上轮授牌读取重装后的身份，+答 另保留 t"),
        "+答": ("G9.判定 G9.身份域", "转换卡接受平民或因果残片"),
    })
    return out
