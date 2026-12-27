"""用 facts、G8、G10 在一张固定盘上手工代入，比较每个分量的完整选项多重集。
只验证此盘的分量，不替代选择后正式提交和延迟/中断的历史核验。
"""
import json
import subprocess
from collections import Counter
from sources import locked, require
from link_modules import entries, width

live = ["AI", "职员", "医生", "男学生"]
next_to = ["AI", "职员"]
rest = ["AI", "医生", "男学生"]
boards = ["医院", "都市", "学校", "神社"]


def change(name,kind,n):
    return [[[name,kind],n]]


def death(*who):
    return [[0,p] for p in who]


def announce(kind, *args):
    return [[["J","0","1","2"],[kind,list(args)]]]


def option(owner=None, args=(), *, adds=(), removes=(), moves=(), deaths=(), exposures=(), attached=(),
           blocked=(), lock=(), meter=0, end=False, night=False, chase=False, world=False, grant=False,
           forbid=False, invoke=None, previous=None, agent=None, messages=()):
    tail = messages
    for x in reversed([adds, removes, moves, deaths, exposures, attached, blocked, lock, meter, end, night,
                       chase, world, grant, forbid, invoke, previous, agent]):
        tail = [x,tail]
    return [[[] if owner is None else [owner],args],tail]


def expected(title,i,call):
    # 盘面固定，直接写出各自可观察的选项、请求和后续寄存值。
    actor = "0" if call else "J"
    def add(people, kind, n, owner=actor):
        return [option(owner,[p],adds=change(p,kind,n),previous=p) for p in people]
    def kill(people, owner=actor):
        return [option(owner,[p],deaths=death(p)) for p in people]
    def movement():
        return [option(actor,[z],moves=[["AI",z]]) for z in boards]
    if title == "猎奇杀人":
        if i == 0:
            return kill(["职员"])
        title,i = "不安扩散",i-1
    if title == "不安扩散":
        return add(live,"不安",2) if i == 0 else add(rest,"密",1)
    if title == "医院事故":
        return [option(deaths=death("医生",None))]
    if title == "恐怖袭击":
        return [option(deaths=death("AI","职员",None))]
    if title == "失踪":
        return movement() if i == 0 else [option(adds=change("都市","密",1))]
    if title == "散播":
        return [option(actor,[p],removes=change(p,"友",2),previous=p) for p in live] if i == 0 else add(rest,"友",2)
    if title == "自杀":
        return [option(deaths=death("AI"))]
    if title == "冲动杀人":
        return [option(actor,["职员"],deaths=death("职员"),previous="职员")]
    if title in ("谋杀","连续杀人"):
        return kill(["职员"])
    if title == "远距离杀人":
        return kill(["AI","男学生"])
    if title == "蝴蝶效应":
        return [option(actor,[p,k],adds=change(p,k,1)) for p in next_to for k in ["友","不安","密"]]
    if title == "邪气污染":
        return [option(adds=change("神社","密",2))]
    if title in ("希望之光","隙间的阳光"):
        return add(live,"希",1,"0")
    if title == "绝望之暗":
        return add(live,"绝",1)
    if title == "伪装自杀":
        return [option(attached=["AI"],forbid=True)]
    if title in ("伪造事件","骤变"):
        return [option(deaths=death(None))]
    if title == "暴乱":
        return [option(deaths=death("AI","职员","男学生"))]
    if title == "破局":
        return [option("0",[p],removes=change(p,"密",2)) for p in live+boards]
    if title == "自白":
        return [option(exposures=[["AI","关键人物"]],messages=announce("揭示","AI","关键人物"))]
    if title == "阴谋活动":
        return [option(actor,["连续杀人"],invoke="MZ.E10"),option(actor,["失踪"],invoke="MZ.E5")]
    if title == "前兆":
        return add(next_to,"不安",1)
    if title == "可疑信件":
        if i == 1:
            return [option(lock=["职员"])]
        return [option(actor,[p,z],moves=[[p,z]],previous=p) for p in next_to for z in boards]
    if title == "封锁":
        return [option() if call else option(blocked=["都市"],messages=announce("封锁","都市"))]
    if title == "银色子弹":
        return [option(end=True)]
    if title == "亵渎杀人":
        return kill(["职员"])+[option(actor,["都市"],adds=change("都市","密",1))]
    if title == "孤守":
        return [option(actor,[z],moves=[["职员",z]]) for z in ["医院","学校","神社"]]
    if title == "死者默示录":
        return [option(deaths=death("AI","职员") if i == 0 else death(None))]
    if title == "污秽溢出":
        return add(live,"不安",2) if i == 0 else [option(actor,[z],adds=change(z,"密",1)) for z in boards]
    if title == "疯狂之夜":
        return [option(night=not call)]
    if title == "言灵诅咒":
        return [option(attached=["AI"])]
    if title == "诅咒活化":
        return [option(attached=["都市"])]
    if title == "送葬":
        return kill(live,"0")
    if title == "发现":
        return [option(meter=1)]
    if title == "廷达罗斯之嗅":
        return [option(chase=True)]
    if title == "灭绝之火":
        return [option() if call else option(deaths=death(None,*live))]
    if title == "疯狂杀人":
        return kill(next_to)
    if title == "集体自杀":
        return [option(deaths=death(*next_to))]
    if title == "奇点":
        return [option(world=True) if call else option(deaths=death(None))]
    if title == "次元断层":
        return [option(actor,[k],world=w) for k,w in [("放弃",False),("移动",True)]] if i == 0 else [option(deaths=death(None))]
    if title == "次元歪曲":
        if i == 1:
            return add(rest,"友",2)
        return [option(actor,[p,k],world=w,adds=change(p,"不安",2),previous=p)
                for p in live for k,w in [("放弃",False),("移动",True)]]
    if title == "次元转换":
        return [option(world=True)]
    if title == "空想事件":
        return [option(actor,[k],invoke="AHR.E"+str(j)) for k,j in [("冲动杀人",1),("次元歪曲",5),("遗失物",9)]]
    if title == "遗失物":
        return add(next_to,"密",1) if i == 0 else movement()
    if title == "遗言":
        return [option(deaths=death("AI"),grant=True)]
    if title == "代行者":
        return [option(actor,[p],agent=p) for p in ["0","1","2"]] if i == 0 else kill(live,"2")
    raise ValueError(title)


def bag(rows):
    keys = Counter()
    for row in rows:
        value = json.loads(json.dumps(row, ensure_ascii=False))
        # G3 死亡请求是保重袋。其余列（含消息和参数）仍逐个比较序列。
        requests = value[1][1][1][1][0]
        requests.sort(key=lambda x: json.dumps(x,ensure_ascii=False))
        keys[json.dumps(value,ensure_ascii=False,separators=(",",":"))] += 1
    return keys


def check():
    req,_ = locked()
    names,_ = entries(req)
    want = {(k,i,invoked):expected(name,i,invoked) for k,name in names.items() if ".E" in k
            for i in range(width(name)) for invoked in [False,True]}
    raw = subprocess.check_output(["lake","env","lean","--run","audit/algebra/ReviewEventRows.lean"])
    count = options = 0
    for line in raw.decode("utf8").splitlines():
        k,(i,(call,rows)) = json.loads(line)
        v = want.pop((k,i,call))
        old,new = bag(v),bag(rows)
        require(old == new, f"{k} {names[k]} 段{i+1} 调用={call} 首差，缺 {old-new}，多 {new-old}")
        count += 1
        options += len(rows)
    require(not want,"缺段 "+str(list(want)[:8]))
    print("93 条目、48 名，实际发生与调用的逐段局部代入", count, "组，", options, "个完整分量")


if __name__ == "__main__":
    check()
