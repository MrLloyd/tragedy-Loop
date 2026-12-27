"""只格式化引擎消息和选项。公开盘面由 F4 公开差分逐条恢复。"""
from itertools import groupby
from .authoring import RULE_NAMES

SEATS = {"J","0","1","2"}


def seat(i):
    return "剧作家" if i=="J" else f"主人公 {int(i)+1}"


def who(s):
    return s if s=="J" else int(s)


def describe(label):
    if "draw" in label:
        return label["draw"]["order"]
    kind, val = next(iter(label["pick"]["arg"].items()))
    if kind=="leader":
        return seat(val["i"])
    if kind=="vote":
        return "一致放弃" if val["giveUp"] else "继续本轮"
    if kind=="answer":
        return " / ".join([*val["key"],val["role"]])
    if kind=="choice":
        return " / ".join([val["name"],*val["args"]])
    return str(val.get("z",kind))


# G2 的能力键指明发动的是哪一项能力。借用能力时并不改变持有者身份。
POWER_NAMES = {
    "密":"主谋 · 放置密谋", "不安":"传谣人 · 放置不安", "友":"布道者 · 放置友好",
    "移动":"魔术师 · 移动角色", "移交":"叙述者 · 移交指示物",
    "偏执狂":"偏执狂 · 放置指示物", "童谣":"童谣 · 放置指示物",
    "尸移":"移动尸体", "杀害":"杀害角色", "尸密":"魔笛手 · 在尸体上放置密谋",
    "失败":"时间旅者 · 本轮失败", "全死":"祭品 · 全员死亡", "主死":"杀害主人公",
}
TOKENS = {"友":"友好","密":"密谋","护":"保护","希":"希望","绝":"绝望"}


def skill_parts(arg):
    kind, args = arg["name"], arg["args"]
    if kind == "友好" and len(args)>=4:
        actor, number, zone, later, *params = args
        name = f"{actor} · 友好能力 {number}"
        if actor in ("医生","教师") and number=="1" and len(params)==2:
            name += " · " + {"1":"放置不安","-1":"移除不安"}[params.pop()]
        if actor=="妹妹" and len(params)==2:
            params = [f"{params[0]} · 友好能力 {params[1]}"]
        if actor=="鉴别员" and len(params)==3:
            source, dest, token = params
            params = [f"{source} → {dest} · {TOKENS.get(token,token)}" if token else f"{source} 与 {dest}"]
        if actor=="上位存在" and len(params)==2:
            name += " · " + TOKENS.get(params[-1],params[-1])
            params.pop()
        if actor=="情报商":
            params = [RULE_NAMES.get(x,x) for x in params]
        if later:
            params.append("后续选择 " + {"1":"增加 1","-1":"减少 1"}.get(later,later))
    elif kind == "能力" and len(args)>=3:
        actor, key, zone, *params = args
        if actor in RULE_NAMES:
            name = RULE_NAMES[actor]+" · "+("放置密谋" if key=="密" else POWER_NAMES.get(key,key))
        elif actor=="御神木" and key=="移交":
            name = "御神木 · 移交指示物"
            params = params[1:]
        else:
            name = actor+" · "+POWER_NAMES.get(key,key)
        if key in ("偏执狂","童谣","移交") and params:
            token = params.pop()
            name = name.removesuffix("指示物")+TOKENS.get(token,token)
        if key in ("移交","移动","尸移") and len(params)==2:
            params = [" → ".join(params)]
        if key=="尸密" and not params:
            name = actor+" · 魔笛手 · 不放置密谋"
    else:
        return RULE_NAMES.get(kind,kind), " / ".join(args)
    return name + (f"（{zone}）" if zone else ""), " / ".join(params)


def skills(labels, group, page):
    buckets = {}
    for i,l in enumerate(labels):
        arg = l["pick"]["arg"].get("choice")
        if not arg or not arg["args"]:
            buckets[(describe(l),i)] = [(i,None)]
            continue
        name, target = skill_parts(arg)
        key = (name,None if target else i)
        buckets.setdefault(key,[]).append((i,target))
    if group is None:
        return dict(skills=[dict(name=k,direct=i) for k,i in buckets])
    if type(group)!=int or not 0<=group<len(buckets):
        raise ValueError("无此能力")
    (name,_),values = list(buckets.items())[group]
    rows = values[18*page:18*(page+1)]
    return dict(skill=group,skillName=name,indices=[i for i,_ in rows],
                options=[v for _,v in rows],more=len(values)>18*(page+1))


def public_view(config, log):
    cells = {}
    news = [["开局",f"{config['m']} · {config['loops']} 轮，每轮 {config['days']} 日"]]
    private = {i:[] for i in SEATS}
    for e in log:
        for m in e["messages"]:
            kind,args = m["kind"],m["args"]
            text = " / ".join(args)
            if set(m["audience"])!=SEATS:
                for i in m["audience"]:
                    private[i].append([kind,text])
                continue
            if kind=="友好声明" and len(args)>=2:
                text = " / ".join([f"{args[0]} · 友好能力 {args[1]}",*args[2:]])
            if kind=="盘面":
                updates=[]
                for part,items in groupby(args,lambda x:x!=";"):
                    if not part:
                        continue
                    row=list(items)
                    split=row.index("=")
                    key,value=tuple(row[:split]),row[split+1:]
                    if value==["撤下"]:
                        cells.pop(key,None)
                    else:
                        cells[key]=value
                    updates.append(" ".join([*key,*value]))
                text=" ｜ ".join(updates)
            news.append([kind,text])
    stats,board,marks={},[],[]
    for key,val in cells.items():
        name=key[0]
        if name=="角色":
            board.append([key[1],val[0],val[1]=="死"])
        elif name not in ("轮","日","阶段","队长"):
            marks.append(" ".join([*key,*val]))
            if name=="实物":
                stats.setdefault(key[1],{})[key[2]]=int(val[0])
            elif name=="附着":
                stats.setdefault(key[1],{})[name]=int(val[0])
            elif name=="放置":
                stats.setdefault(key[2],{})[seat(key[1])]=val[0]
    phase=cells.get(("阶段",),["开局"])[0]
    return dict(loop=int(cells.get(("轮",),[1])[0]),day=int(cells.get(("日",),[0])[0]),
                phase=int(phase) if phase.isdecimal() else phase,
                leader=int(cells["队长",][0]) if ("队长",) in cells else None,
                news=news,board=sorted(board),marks=marks,stats=stats),private

