"""编辑器数据适配。身份槽和角色目录只读 authoring.lean 导出的 F1、F2 结果。

草稿可不完整。提交后由正式程序统一判断制作是否合法。
"""
from copy import deepcopy
import json
from pathlib import Path


_BOOK = json.loads(Path(__file__).with_suffix(".json").read_text(encoding="utf8"))


RULE_NAMES = {key: row[1] for module in _BOOK["modules"].values()
              for key,row in module["rules"].items()}


def _sample(c):
    pub = {k: c[k] for k in ("m","seats","talk","special","loops","days","d") if k in c}
    pub["calendar"] = {str(row["day"]): [row["title"],row["note"]] for row in c["calendar"]}
    sec = dict(title=c["title"], y=c["y"], x=c["x"], extras=c["extra"],
               roster=[], roles={}, origins={}, sources={}, events={})
    for a in c["roster"]:
        name, role = a["name"], a["role"]
        sec["roster"].append(name)
        sec["origins"][name] = a["origin"]
        if role is not None:
            sec["roles"][name] = (role["front"] if role["back"] is None else
                                  [role["front"],role["back"]])
        if a["sources"]:
            sec["sources"][name] = a["sources"]
    for row in c["calendar"]:
        sec["events"][str(row["day"])] = [row["event"],row["actor"],row["secret"]]
    return dict(pub=pub, sec=sec)


def catalog():
    result = deepcopy({k: _BOOK[k] for k in ("origins","copyOnly","modules")})
    for m, module in result["modules"].items():
        module["sample"] = _sample(deepcopy(_BOOK["presets"][m][0]))
    return result


def demo(m):
    """原始选择和抽取标签。自动边由正式程序按需插入。"""
    return deepcopy(_BOOK["presets"][m][1])


def slots(m, rules, extras):
    """槽的参数是所选规则集。剧本中的 X 顺序另由 config 原样传送。"""
    if not rules or m not in _BOOK["modules"] or any(
            k not in _BOOK["modules"][m]["rules"] for k in rules):
        raise ValueError("所选规则与模组不符")
    key = "|".join([rules[0], *sorted(rules[1:])])
    cases = _BOOK["suggestions"].get(key)
    if not cases:
        raise ValueError("请检查所选 Y、X")
    fields = {k for when, _ in cases for k in when}
    value = {k: extras[k] for k in fields if k in extras}
    for when, result in cases:
        if when == value:
            return deepcopy(result)
    raise ValueError("请检查附参 " + "、".join(sorted(fields)))


def _face_label(role):
    return f"表 {role[0]} / 里 {role[1]}" if isinstance(role,list) else role


def _form(data):
    """只排列已导出的菜单和值。下拉项是可编辑的输入，不表示通过制作检查。"""
    p,s=data["pub"],data["sec"]
    m=_BOOK["modules"][p["m"]]
    rules=[s["y"],*s["x"]]
    warning=""
    try:
        provided=slots(p["m"],rules,s["extras"])
    except ValueError as exc:
        provided=[]
        warning=str(exc)
    rule_rows=[]
    for i,selected in enumerate(rules):
        kind=m["rules"][selected][0]
        items=[[key,title+" · "+desc] for key,(tag,title,desc) in m["rules"].items() if tag==kind]
        rule_rows.append(dict(index=i-1,name=kind+str(i or ""),value=selected,items=items))

    def code(face,src):
        return json.dumps([face,src],ensure_ascii=False,separators=(",",":"))

    # 身份目录与带来源的槽分别列出。没有来源的原输入不能被静默改成第一个同名槽。
    menu=[[code(face,src),_face_label(face)+" · "+"+".join(k for k,_ in src)]
          for face,src,_ in provided]
    menu.extend([code(role,None),role] for role in m["roles"])
    cards=[]
    for name in s["roster"]:
        if name in _BOOK["copyOnly"]:
            role=dict(note="附参指定复制对象")
        else:
            face=s["roles"][name]
            value=code(face,s["sources"].get(name))
            items=menu.copy()
            if not any(k==value for k,_ in items):
                items.append([value,_face_label(face)+"（原输入）"])
            role=dict(items=items,value=value)
        origins=_BOOK["origins"][name]
        origin=(dict(items=origins,value=s["origins"][name]) if origins else dict(note="无预填初区"))
        cards.append(dict(name=name,role=role,origin=origin))

    calendar=[]
    actors=[*s["roster"],*_BOOK["boards"]]
    for d in sorted(s["events"],key=int):
        event,actor,secret=s["events"][d]
        title,note=p["calendar"][d]
        items=[["","请选择当事人或版图"],*actors]
        if actor and actor not in actors:
            items.append([actor,actor+"（原输入）"])
        calendar.append(dict(day=int(d),event=event,actor=actor,actors=items,secret=secret,title=title,note=note))

    return dict(modules=list(_BOOK["modules"]),warning=warning,rules=rule_rows,
                switches=[["d","决战"],["talk","商议"]] if "d" in p else [],
                slots=[f"{_face_label(face)} × {n}" for face,_,n in provided],
                people=list(_BOOK["origins"]),cards=cards,events=list(m["events"].items()),
                calendar=calendar)


def _calendar(data, req):
    """同一日期的公开输入与真实输入一起编辑。不根据事件或其他日期推断当事人。"""
    p,s=data["pub"],data["sec"]
    events,public=s["events"],p["calendar"]
    titles=_BOOK["modules"][p["m"]]["events"]
    action=req["action"]
    if action=="addEvent":
        day=1
        while str(day) in events:
            day+=1
        key=req["key"]
        events[str(day)]=[key,"",""]
        public[str(day)]=[titles[key],""]
        p["days"]=max(p["days"],day)
        return
    old=str(req["day"])
    if action=="removeEvent":
        del events[old],public[old]
    elif action=="eventName":
        key=req["key"]
        events[old][0]=key
        public[old][0]=titles[key]
    elif action=="eventDay":
        day=req["value"]
        if type(day) is not int or day<1:
            raise ValueError("请填写正整数日期")
        if str(day)!=old:
            if str(day) in events:
                raise ValueError("该日已有记录，请先移开原记录")
            events[str(day)]=events.pop(old)
            public[str(day)]=public.pop(old)
            p["days"]=max(p["days"],day)


def edit_draft(req):
    data = deepcopy(req["data"])
    s, m = data["sec"], data["pub"]["m"]
    roster = s["roster"]
    action=req["action"]
    if action=="form":
        return dict(data=data,form=_form(data))
    if action=="preset":
        data=_sample(deepcopy(_BOOK["presets"][req.get("module",m)][0]))
    elif action=="rule":
        if req["index"]<0:
            s["y"]=req["key"]
        else:
            s["x"][req["index"]]=req["key"]
        s["sources"]={}
    elif action=="role":
        name=roster[req["index"]]
        role,source=json.loads(req["value"])
        s["roles"][name]=role
        if source is not None:
            s["sources"][name]=source
        else:
            s["sources"].pop(name,None)
    elif action in ("addEvent","removeEvent","eventName","eventDay"):
        _calendar(data,req)
    elif action=="person":
        index, name = req["index"], req.get("name")
        role, source = _BOOK["common"], None
        if index >= 0:
            old = roster.pop(index)
            role = s["roles"].pop(old, role)
            source = s["sources"].pop(old, None)
            s["origins"].pop(old, None)
        if name:
            if name in roster or name not in _BOOK["origins"]:
                raise ValueError("角色重复或不在目录")
            roster.insert(len(roster) if index < 0 else index, name)
            if name not in _BOOK["copyOnly"]:
                s["roles"][name] = role
            if name in _BOOK["ordinary"] and source:
                s["sources"][name] = source
            s["origins"][name] = next(iter(_BOOK["origins"][name]), None)
    elif req["action"] == "distribute":
        choices = slots(m, [s["y"], *s["x"]], s["extras"])
        rows = [(role, source) for role, source, n in choices for _ in range(n)]
        cast = [name for name in roster if name in _BOOK["ordinary"]]
        if len(rows) > len(cast):
            return {"error": f"请先增加 {len(rows)-len(cast)} 名可分配角色"}
        s["sources"] = {}
        for i, name in enumerate(cast):
            if i < len(rows):
                role, source = rows[i]
                s["roles"][name] = deepcopy(role)
                s["sources"][name] = deepcopy(source)
            else:
                s["roles"][name] = _BOOK["common"]
    else:
        raise ValueError("未知草稿操作")
    return dict(data=data,form=_form(data)) if req.get("form") else data


def _face(role):
    if role is None:
        return None
    if isinstance(role, list):
        front, back = role
        return dict(front=front, back=back)
    return dict(front=role, back=None)


def config(data):
    """分离的公开与秘密日历按日期复接，不传入任何选择建议或界面状态。"""
    pub, sec = data["pub"], data["sec"]
    if pub["calendar"].keys() != sec["events"].keys():
        raise ValueError("请核对公开与真实日历的日期")
    days = []
    for date in sorted(pub["calendar"], key=int):
        title, note = pub["calendar"][date]
        event, actor, secret = sec["events"][date]
        days.append(dict(day=int(date), title=title, note=note, event=event, actor=actor, secret=secret))
    roster = [dict(name=a, role=_face(sec["roles"].get(a)), origin=sec["origins"].get(a),
                   sources=sec["sources"].get(a, [])) for a in sec["roster"]]
    return deepcopy(dict(pub, calendar=days, title=sec["title"], y=sec["y"], x=sec["x"],
                         roster=roster, extra=sec["extras"]))
