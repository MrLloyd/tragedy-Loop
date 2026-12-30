"""只消费 J 初见和本人交错列。结果仅作离线断言。"""
import json


def changes(args):
    start = 0
    while start < len(args):
        eq = args.index("=", start)
        end = args.index(";", eq)
        yield args[start:eq], args[eq+1:end]
        start = end+1


def flags(view, recover):
    c = json.loads(view.initial)["secret"]
    result = {k:set() for k in ("free","protection","locked")}
    phase = actor = sister = None
    loc, due, direct = {}, set(), set()
    rows = view.messages
    groups = iter(view.groups)
    remaining = 0
    for i,(kind,args) in enumerate(rows):
        if kind=="复原":
            for values in result.values():
                values.clear()
            due.clear()
        if kind=="盘面":
            delta = dict(changes(args))
            if ("阶段",) in delta:
                phase, = delta["阶段",]
                actor = sister = None
                direct.clear()
                if phase=="轮初":
                    for values in result.values():
                        values.clear()
                    due.clear()
                if phase=="1" and ("日",) in delta:
                    result["locked"] = due
                    due = set()
            moved = set()
            for key,value in delta.items():
                if key[0]=="角色":
                    a = key[1]
                    if a in loc and loc[a]!=value[0]:
                        moved.add(a)
                    loc[a] = value[0]
            if c["m"]=="MC" and moved:
                if phase=="6" and actor=="AI":
                    due.update(moved-{"从者"} or moved)
                if phase=="7":
                    # 非从者只有直接移动。分批时先报非从者，J 回执其后才到。
                    due.update(moved-{"从者"})
                    if "从者" in moved and "从者" in direct:
                        due.add("从者")
        if kind=="选择":
            if not remaining:
                remaining, = next(groups)
                direct.clear()
            remaining -= 1
            if (phase=="7" and c["m"]=="MC" and len(args)==2
                    and args[1] in ("学校","都市","神社","医院")):
                direct.add(args[0])
        if kind=="拒绝":
            actor = sister = None
        if kind!="友好声明":
            continue
        actor, number, *targets = args
        inner = actor==sister
        sister = targets[0] if actor=="妹妹" else None
        if (actor,number) not in (("小女孩","1"),("医生","2"),("从者","1")):
            continue
        people,cells = recover(c,rows[:i])
        if phase=="6" and not inner and people[actor]["ignore"]:
            # 手动回应只在 J 明示接受后计入。必拒和仍在等待都不计。
            nxt = i+1
            if nxt<len(rows) and rows[nxt][0]=="盘面":
                nxt += 1
            if rows[nxt:nxt+1] != (("选择",("接受",)),):
                continue
        if phase=="6" and "LL.R11" in c["x"]:
            contacts = set(cells.get(("标志","沟通"),[])) | {actor}
            suppressed = c["y"]=="LL.R5" and any(
                v["role"]=="关键人物" and ("实物",a,"希") in cells for a,v in people.items())
            if len(contacts)>=6 and not suppressed:
                continue
        if actor=="从者":
            result["protection"].add(targets[0])
        else:
            result["free"].add("住院患者" if actor=="医生" else actor)
    assert not remaining and not list(groups)
    return result

