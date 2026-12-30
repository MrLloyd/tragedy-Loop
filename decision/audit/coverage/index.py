"""离线结构核对。表内的分派和见证由审阅者标注，不执行游戏规则。"""
from pathlib import Path
import hashlib
import json
import re
import sys

here = Path(__file__).resolve().parent
root = here.parents[2]
lean = root / "lean"
audit = lean / "audit/algebra"
read = lambda path: path.read_text(encoding="utf8")
rules = lambda name: read(lean / "Rules" / (name + ".lean"))


def table(name, header, rows):
    body = "\n".join("\t".join(map(str, row)) for row in [header, *rows]) + "\n"
    path = here / (name + ".tsv")
    if "--write" in sys.argv:
        path.write_text(body, encoding="utf8")
    else:
        assert read(path) == body, name
    print(name, len(rows))


def nodes():
    graph = json.loads(read(audit / "expression-graph.json"))["graph"]
    keys = {int(k.split("/")[2]): k for k in graph if k.startswith("节点/")}
    assert sorted(keys) == list(range(257))
    # 表达图仅列调用与读取，字面量菜单须从构造器补回。
    found = {i for i,k in keys.items() if any("/offer" in row[0]
             for field in ("calls","reads") for row in graph[k][field])}
    literal = {0,2,4,111,118,208}
    death = [64,92,104,223,240,251]+list(range(126,187,12))
    offers = {0,2,3,4,8,10,12,16,22,26,27,28,29,33,36,45,47,59,60,62,89,101,111,
              117,118,196,200,203,206,207,208,209,215,235,246}
    for i in death:
        offers.update([i,i+3])
        literal.add(i+3)
    for i in range(120,192,12):
        offers.update([i+1,i+2,i+4])
    assert found == offers-literal, (found ^ (offers-literal))
    reached = {0,2,3,4,8,10,12,16,22,26,27,28,29,36,59,60,89,121,133,196}
    rows = []
    for i in sorted(offers):
        who = "J"
        if i in {0,4,33,47,62,111,203,*range(124,185,12)}:
            who = "H"
        if i in {22,27,196,235,246}:
            who = "队长"
        who = {3:"抽取",8:"资格席",10:"C",28:"次席",29:"末席",206:"原使用者",
               209:"原使用者",215:"原使用者"}.get(i,who)
        if i in range(121,182,12):
            who = "逐分量见模组表"
        if i in range(122,183,12):
            who = "孤守调用者或J"
        talk = "H" if i in (0,3,4) else "资格席" if i==8 else "常规"
        rows.append([keys[i],who,talk,"实" if i in reached else "局","构造器" if i in literal else "表达图及构造器"])
    table("controls",["点号/序号/名称","控制","商议","本批","依据"],rows)


def cards():
    ids = {x[0][2:]:x[9] for line in read(audit/"binding-index.tsv").splitlines()
           if (x:=line.split("\t"))[0].startswith("K.") and x[1]=="常量"}
    domains = rules("FriendlyDomain").split("def parameterGroups")[1].split("def matchesGift")[0]
    args = {}
    for line in domains.splitlines():
        if '[("' not in line:
            continue
        for name,num in re.findall(r'\("([^"]+)",(\d+)\)',line):
            assert (name,int(num)) not in args
            args[name,int(num)] = line.split("],",1)[1].strip().rstrip(",]").removesuffix(")")
    rows = []
    for line in rules("Constants").splitlines():
        if "-- K." not in line:
            continue
        name = line.split("-- K.")[1]
        source = json.loads(read(root/"facts/data/characters"/(ids[name]+".json")))
        assert source["title"] == name
        gifts = source["fields"].get("友好能力",[])
        vals = re.findall(r'\.pair \(\.n (\d+)\) \(\.b (true|false)\)',line)
        assert [int(t) for t,_ in vals] == [a["threshold"] for a in gifts],name
        if not vals:
            rows.append([name,ids[name],0,"—","—","无友好","—"])
        for i,(t,once) in enumerate(vals,1):
            rows.append([name,ids[name],i,t,"轮" if once=="true" else "阶段",
                         args.pop((name,i)),"实声明" if name in {"女学生","男学生","学者","医生"} and i==1 else "局"])
    assert not args and len(rows)==50 and len(set(x[0] for x in rows))==37
    table("cards",["卡","事实ID","号","门槛","限次","首参表达式","本批"],rows)


def modules():
    constants = rules("Constants")
    keys = set(re.findall(r'-- ([A-Z+]+\.[RIE]\d+)$',constants,re.M))
    event = rules("EventEffects")
    recipes = event.split("def recipes :")[1].split("def Recipe.steps")[0]
    recipes = recipes.replace("plotOptions.source",'"MZ.E11"').replace("dreamOptions.source",'"AHR.E7"')
    catalog = {k:title for group,title in re.findall(r'⟨\[(.*?)\],\s*"([^"]+)"',recipes,re.S)
               for k in re.findall(r'"([^"]+)"',group)}
    fixed = set("医院事故 自杀 邪气污染 伪装自杀 伪造事件 暴乱 封锁 恐怖袭击 银色子弹 死者默示录 疯狂之夜 言灵诅咒 诅咒活化 发现 廷达罗斯之嗅 灭绝之火 集体自杀 奇点 次元转换 遗言 骤变".split())
    points = {"主谋":"59","传谣人":"59","无面者":"59","深潜者":"59","不安定因子":"59",
              "怪杰":"59/101","邪教徒":"36","偏执狂":"59","魔术师":"59","布道者":"59/死时",
              "童谣":"59/60","叙述者":"59","忍者":"60/207/自白","魔笛手":"101/60",
              "杀人狂":"101","投毒者":"101","丧尸":"101/60","侦探":"117","巫师":"235/246"}
    points.update(dict.fromkeys("胆小鬼 心理医生 鬼魂".split(),"45"))
    points.update(dict.fromkeys("梦魇 杀手 求爱者 狼人 次元旅者 时间旅者 祭品 吸血鬼".split(),"60"))
    special = {"MZ.R1":"12","MZ.R11":"12","HSA.R3":"16/60","HSA.R12":"16",
               "LL.R8":"10","LL.R5":"资格","LL.R10":"资格","LL.R11":"资格"}
    special.update(dict.fromkeys("FS.R6 BTX.R11 BTX+.R11 WM.R9 MZ.R6 LL.R7 HSA.R9".split(),"59"))
    special.update(dict.fromkeys("AHR.R12 LL.R2 LL.R4".split(),"60"))
    rows = []
    for line in read(audit/"module-index.tsv").splitlines()[1:]:
        k,title,chain,n,desc,_ = line.split("\t")
        keys.remove(k)
        kind = k.split(".")[1][0]
        if kind=="E":
            assert catalog.pop(k)==title,k
            p = "自动" if title in fixed else "J"
            if k in "BTX+.E4 LL.E5 MZ.E7 HSA.E10 WM.E9 AHR.E11".split():
                p = "队长"
            p = {"代行者":"J→指定席","自白":"活忍者J，否则自动","孤守":"J整组或分量",
                 "次元断层":"J可弃","次元歪曲":"J可弃移动→J","失踪":"J→自动",
                 "可疑信件":"J→自动","阴谋活动":"J→子段","空想事件":"J→子段"}.get(title,p)
        else:
            p = (points.get(title) if kind=="I" else special.get(k)) or "无独立选参标注"
        rows.append([k,title,n or "—",p,desc])
    assert not catalog and not keys and len(rows)==306
    table("modules",["键","名称","段数","真事件控制或关联序号","局部条件与实参索引"],rows)


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("请启用断言")
    release=json.loads(read(audit/"release.json"))
    for k,h in release["源码"].items():
        assert hashlib.sha256((lean/k).read_bytes()).hexdigest()==h,k
    print("发布源码",len(release["源码"]))
    nodes()
    cards()
    modules()
