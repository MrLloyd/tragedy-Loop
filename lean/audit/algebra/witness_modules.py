"""模组、G8、G10、项目裁定的见证。原键来自锁定数学稿，测试只代入正式公式。"""
from collections import defaultdict
import re
from link_modules import links, table_links, sections, chain
from sources import require

prefix = {
    "wr":"audit/algebra/wm_review.py", "wc":"audit/algebra/ReviewWM.lean",
    "dlt":"audit/algebra/ReviewConversion.lean", "pr":"tests/Prefix.py",
    "s":"audit/algebra/ReviewScenarios.lean", "m":"audit/algebra/ReviewModules.lean",
    "o":"audit/algebra/review_scenarios.py", "f":"audit/algebra/review_flow.py",
    "u":"audit/algebra/review_modules.py", "a":"audit/algebra/review_abilities.py",
    "b":"audit/algebra/bindings.py", "i":"audit/algebra/independent.py",
    "e":"audit/algebra/review_event_rows.py", "q":"audit/algebra/events_q3.py",
    "w":"audit/algebra/death_wm.py", "v":"audit/algebra/source_values.py",
    "c":"tests/CastingCases.py", "x":"tests/Casting.lean", "g":"tests/Friendly.lean",
    "d":"tests/Deal.lean", "r":"tests/FinaleRound.lean", "j":"tests/Finale.lean",
    "p":"tests/DeathFlow.lean", "z":"tests/DeathArea.lean", "t":"tests/Events.lean",
}

# 每一列依次对应该条目在原数据中的第几项能力或效果，斜线拆分不同来源锚点。
rules = """
FS.R1 s.endings
FS.R2 s.endings
FS.R5 c.fixtures
FS.R6 s.powers
BTX.R1 f.production s.endings
BTX.R2 s.endings
BTX.R3 s.endings/s.butterfly
BTX.R4 s.endings
BTX.R6 s.firstDay
BTX.R8 s.dealCases/s.force
BTX+.R13 s.firstDay
MZ.R1 s.firstDay/s.follow s.firstDay
MZ.R2 c.fixtures/f.production s.endings
MZ.R3 s.endings
MZ.R6 s.powers
MZ.R7 s.dealCases
MZ.R8 s.endings
MZ.R9 f.production s.passageTest
MZ.R11 s.firstDay
MC.R1 s.endings
MC.R2 s.endings
MC.R3 s.passageTest
MC.R5 s.endings
MC.R10 s.endings
MC.R12 s.firstDay
HSA.R1 s.dealCases/s.force/s.ninth
HSA.R3 m.curse s.follow/s.ninth
HSA.R5 f.casting
HSA.R7 f.casting
HSA.R9 s.powers
HSA.R12 m.curse
WM.R1 s.endings
WM.R3 s.endings
WM.R4 s.endings
WM.R5 s.endings
WM.R10 s.triggers
WM.R11 s.locks c.fixtures
AHR.R1 s.endings
AHR.R3 f.ahr/f.check
AHR.R4 s.endings
AHR.R5 s.endings
AHR.R6 s.dealCases/g.edges
AHR.R9 f.production
AHR.R10 s.dealCases/s.force
AHR.R12 s.ninth
LL.R1 f.production s.endings
LL.R2 s.ninth s.triggers/m.plot
LL.R4 s.endings s.ninth
LL.R5 s.locks/g.lock j.llTests
LL.R8 j.llTests/i.compare
LL.R9 f.casting
LL.R10 s.locks
LL.R11 s.lockAndJoint/g.lock
"""
roles = """
主谋 s.powers
亲友 s.endings/m.friend m.friend/s.follow
传谣人 s.powers
关键人物 s.triggers
杀人狂 s.force/o.solitary
杀手 s.ninth s.ninth
邪教徒 d.effects
不安定因子 s.powers m.plot/s.triggers
心上人 s.triggers
时间旅者 s.dealCases s.ninth
求爱者 s.triggers s.ninth
因果残片 s.firstDay/s.opening s.firstDay/s.opening
强迫症 c.fixtures/f.check s.passageTest
忍者 s.ninth m.ninja/g.traits
预言家 s.dealCases s.passageTest
魔术师 s.powers s.triggers
侦探 f.production s.passageTest/s.unusual
偏执狂 s.powers
双胞胎 f.production s.passageTest
心理医生 s.force
愚者 c.fixtures t.mc/p.mc
投毒者 s.force s.force
丧尸 s.force s.ninth
吸血鬼 s.ninth s.ninth
梦魇 s.ninth s.ninth
狼人 s.ninth s.dealCases
纸老虎 s.dealCases
胆小鬼 s.force
鬼魂 s.force
巫师 s.endings g.traits
无面者 s.powers s.powers/s.triggers
深潜者 s.powers s.triggers/w.check
目击者 s.force
祭品 s.ninth s.passageTest f.production
叙述者 s.powers s.firstDay
布道者 s.powers s.triggers
提线木偶 s.moves/g.traits
次元旅者 s.dealCases s.ninth
爱丽丝 s.endings s.moves/s.follow
童谣 s.moves/a.chorus/g.chorus s.powers s.ninth
魔笛手 s.force m.piper
密钥 s.triggers/g.edges s.triggers
怪杰 s.powers/s.force f.casting
监视者 s.passageTest
网络名流 s.triggers s.locks/s.follow
"""
# 每条事件都有两个入口逐段代入并核对完整分量，以下另列复合边。
detail = {
    "蝴蝶效应":"s.butterfly","谋杀":"s.butterfly","医院事故":"s.events/z.sceneTest", "恐怖袭击":"z.sceneTest", "猎奇杀人":"t.mc/t.maxStages",
    "次元歪曲":"t.maxStages/pr.event_prefix", "遗失物":"t.maxStages", "空想事件":"t.maxStages/a.chorus",
    "冲动杀人":"a.chorus", "伪造事件":"s.events", "自白":"m.ninja", "疯狂之夜":"m.night",
    "死者默示录":"s.events", "银色子弹":"u.silver", "孤守":"q.main", "灭绝之火":"s.events/wr.cross/wr.ai",
    "代行者":"s.lockAndJoint","奇点":"s.singular","封锁":"s.eventEnd/pr.event_prefix",
}


def rows(raw):
    return {k: data for k,*data in (line.split() for line in raw.strip().splitlines())}


def expand(key):
    result = []
    for tok in key.split("/"):
        tag,anchor = tok.split(".")
        result.append(prefix[tag]+"#"+anchor)
    return result


def subjects(req, names, table, clauses):
    raw,byname = rows(rules),rows(roles)
    parts = defaultdict(list)
    source = {}
    for k,title in names.items():
        key = chain(k)[-1]
        if ".E" in k:
            opt = "e.expected/e.check"
            if title in detail:
                opt += "/"+detail[title]
            refs = [opt]*len(table[k][1])
        elif ".I" in k:
            refs = byname.get(title,[])
        else:
            refs = raw.get(key,[])
        # 原表两个不同卡面栏有时共享同一语义项，按语义而非字符数定位。
        for addr,(terms,note) in clauses.items():
            if not addr.startswith(k+"/") or addr.endswith("/引式"):
                continue
            pos = int(addr[-1])-1
            require(pos < len(refs), "能力序号 "+addr)
            active = refs[pos]
            if addr=="WM.I6/能力2":
                active += "/wr.interrupt"
            source[addr] = active
            parts[k].append(active)
        if not parts[k]:
            parts[k].append("s.dealCases" if title == "永生者" else "v.source_map/x.matrix")
        if k+"/引式" in clauses:
            source[k+"/引式"] = "b.confirm/b.module_index/"+"/".join(parts[k])
    require(set(source)==set(clauses),"卡面见证差集")
    return source,parts

# 原稿无独立条目的段落另列样本。一个段落内有多条义务时按分句拆开。
areas = {
    ("记法与共同证明",7): "s.powers s.ninth s.countTest/m.plot s.countTest m.curse e.expected/t.permuteSources s.ninth/s.force/m.curse s.route/s.events g.refusals/s.powers s.force/s.powers s.triggers s.events/s.endings t.mc/m.night".split(),
    ("记法与共同证明",9): "s.passageTest z.checkCase g.domains/s.force q.main t.maxStages/t.mc b.event_plan/e.check x.matrix".split(),
    ("FS",13):"o.setup/x.matrix",
    ("BTX+",60):"o.setup/c.fixtures/j.run",
    ("MZ",77):"s.firstDay/f.ex_relay",
    ("MC",98):"s.firstDay/t.mc/u.silver",
    ("HSA",127):"g.chorus/g.domains",
    ("HSA",154):"m.curse s.follow s.follow s.follow s.follow s.curse s.curse s.curse s.follow s.curse g.exZones/f.ex_relay".split(),
    ("WM",162):"s.locks/w.check g.refusals s.wmBoundary w.check/s.wmBoundary s.countTest w.check/p.wm/wc.regression/wc.mutants/wr.interrupt w.check/p.wm/wc.regression/wc.mutants".split(),
    ("AHR",182):"s.moves/s.locks j.ahrTests/s.dealCases/s.afterMove d.oneDay/s.passageTest g.domains/s.passageTest g.edges/s.dealCases g.refusals s.countTest".split(),
    ("AHR",201):"s.moves/s.afterMove s.moves s.moves/g.refusals s.moves s.afterMove g.scholar".split(),
    ("AHR",217):"e.check/s.singular/s.unusual",
    ("AHR",221):"s.firstDay/d.effects/d.recovery",
    ("AHR",223):"s.moves/s.afterMove/g.chorus/s.follow",
    ("LL",228):"r.draw/o.setup/j.llTests",
    ("LL",239):"s.locks/g.lock/i.compare/j.llTests",
    ("LL",266):"s.triggers/s.locks",
    ("LL",267):"g.lock",
    ("LL",270):"s.locks/g.lock",
    ("LL",272):"s.locks/s.lockAndJoint/g.lock/s.triggers/j.llTests/s.follow",
    ("G8",77):"s.events/u.silver s.eventEnd s.events s.events/m.night q.main".split(),
    ("G8",79):"s.passageTest",
    ("G8",81):"s.unusual/s.passageTest",
    ("G8",82):"s.unusual s.passageTest s.unusual s.passageTest s.passageTest/s.countTest s.unusual u.silver/m.night".split(),
    ("G8",83):"s.unusual/s.passageTest",
    ("G8",85):"s.events/m.night s.events s.events/m.night q.main/t.permuteSources s.unusual/t.mc/u.silver u.silver".split(),
    ("G8",87):"b.event_plan/e.check s.unusual t.maxStages t.sweep q.main/s.lockAndJoint e.check e.check t.sweep/s.eventEnd s.passageTest/z.checkCase s.eventEnd s.eventEnd s.eventEnd s.eventEnd s.eventEnd s.events s.events t.mc t.mc/p.mc u.silver/i.compare".split(),
    ("G8",89):"u.silver t.maxStages/a.chorus u.silver/s.events m.night e.check/s.eventEnd a.chorus".split(),
    ("G10",95):"z.checkCase/z.sceneTest/m.plot",
    ("G10",97):"z.checkCase",
    ("G10",98):"z.checkCase",
    ("G10",99):"z.defense/s.events",
    ("G10",101):"z.sceneTest/z.defense/s.events/m.plot",
}
for n in range(232,238):
    areas["LL",n] = "r.draw/j.drawTests"

extra = {
    "D":"o.setup/o.votes", "Q1":"r.ordinary/f.duel", "Q2":"s.curse", "Q3":"pr.run/q.main",
    "+配":"c.fixtures/b.converted_sites/dlt.check", "+答":"j.run/i.compare/dlt.check",
    "BTX+/67.1":"c.fixtures/b.converted_sites/dlt.check/j.run", "MZ/77.6":"s.follow",
    "MZ/79.4":"m.ninja", "AHR/217.3":"s.singular","AHR/217.4":"s.singular",
    "AHR/217.5":"s.unusual","LL/272.4":"s.lockPriority","LL/272.5":"g.lock",
    "LL/272.6":"g.lock/s.locks", "LL/272.11":"s.lockAndJoint", "LL/272.12":"s.triggers",
    "LL/272.13":"s.follow",
}


def witnesses(req):
    all_links = links(req)
    names,table,clauses = table_links(req)
    refs,parts = subjects(req,names,table,clauses)
    for scope,group in sections.items():
        for line,items in group.items():
            for i,words in enumerate(items,1):
                if not words:
                    continue
                name = f"{scope}/{line}.{i}"
                paths = []
                for tok in words.split():
                    if re.fullmatch(r"[RIE]\d+",tok):
                        paths += parts[scope+"."+tok]
                block = areas.get((scope,line))
                if not paths:
                    require(block,"缺见证 "+name)
                    paths.append(block[i-1] if isinstance(block,list) else block)
                refs[name] = "/".join(paths)
    for k,path in extra.items():
        refs[k] = refs[k]+"/"+path if k in refs else path
    require(set(refs)==set(all_links),"分句证据差集 "+str(set(refs)^set(all_links)))
    out = {}
    for k,raw in refs.items():
        anchors = list(dict.fromkeys(expand(raw)))
        note = all_links[k][1]
        if re.match(r"^[A-Z+]+\.E\d+/",k):
            note = "实发与调用两种当事序逐段核验 19 列，"+note
        if k.endswith("/引式"):
            note = "逐层解析并核对沿用项，"+note
        kind = "局部代入"
        if k == "记法与共同证明/9.7":
            kind = "构造"
            note = "逐项代入的适用边界。制作冲突、证据未定仍由对应的诊断处理。"
        elif set(raw.split("/")) <= {"v.source_map","x.matrix","b.confirm","b.module_index"}:
            kind = "构造"
            note = "仅槽或静态身份特性，检查配置常量与装配。"+note
        elif all(x.startswith(("o.","u.","a.","q.","i.","w.","pr.")) and x!="o.solitary" for x in raw.split("/")):
            kind = "合法历史"
        out[k] = kind," ".join(anchors),note
    return out
