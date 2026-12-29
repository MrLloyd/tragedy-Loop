"""从 lean 运行。冻结来源 → 实参和装配路径，及导出根/子式 → 来源实例。"""
import argparse
from collections import Counter, defaultdict
from copy import deepcopy
import csv
import io
import json
import re

import link_modules
from source_values import atom, source_map
from sources import digest, export, home, inspect, locked, require, resolve, walk


def expressions(data):
    out = {"式/"+f["key"]:f for f in data["formula"]}
    out.update({f"节点/{n['point']}/{i}/{n['key']}":n for i,n in enumerate(data["node"])})
    out["发布"] = data["publish"][0]
    out["有效"] = data["policy"][0]
    return out


def event_plan(names, data):
    # 以 facts 的作用域和标题、独立段数为预期，不由 recipes 回填。
    events = {k:(name,link_modules.width(name)) for k,name in names.items() if ".E" in k}
    actual = data["catalogue"][0]
    require(len(actual) == len(events) == 93 and len(set(events.values())) == 48, "事件条数")
    require({k:tuple(v) for k,v in actual} == events, "事件目录错位")
    f = {d["key"]: d for d in data["formula"]}
    plans = atom(resolve(f["G8.段列"], "/body/fold/xs/lit/v"))
    want = {k:[(k,i) for i in range(n)] for k,(_,n) in events.items()}
    require(len(plans) == len(want) and dict(plans) == want, "实装段列错位")
    paths = {}
    condition = f["G8.分量"]["body"]
    outer = "/body"
    ordinal = None
    seen = set()
    while "cond" in condition:
        row = condition["cond"]
        selection = row["test"]["bin"]
        require(selection["op"] == "member", "当事段选择")
        keys = atom(selection["x"]["lit"]["v"])
        require(keys and all(key in events for key in keys), "段键缺失")
        title, length = events[keys[0]]
        require(set(keys) == {k for k,(t,_) in events.items() if t == title}, "事件共式错绑 "+title)
        require(len(set(keys)) == len(keys) and title not in seen, "重复分量 "+title)
        seen.add(title)
        head = selection["y"]["un"]
        if ordinal is None:
            ordinal = head["x"]
            require({v["name"] for _,tag,v in walk(ordinal) if tag == "field"} == {"eventTracks"}
                    and {v["name"] for _,tag,v in walk(ordinal) if tag == "var"} == {"当事序"},
                    "段键读取的实参")
        require(head == {"op":"fst","x":ordinal}, "事件键读取次序")
        current = row["yes"]
        path = outer+"/cond/yes"
        addresses = []
        for i in range(length):
            branch = current["cond"]
            test = branch["test"]["bin"]
            require(test == {"op":"eq","x":{"un":{"op":"snd","x":ordinal}},"y":{"lit":{"v":{"n":{"v":i}}}}},
                    "事件段号 "+title)
            target = f"G8.{title}/{i+1}"
            call = branch["yes"]
            require(call == {"call":{"key":target,"arg":{"var":{"name":"当事序"}}}}, "段实参 "+target)
            require(f[target]["arg"] == "当事序" and f[target]["input"] == "nat", "段形参 "+target)
            require(resolve(f["G8.分量"], path+"/cond/yes") == call, "坐标 "+target)
            addresses.append(path+"/cond/yes")
            path += "/cond/no"
            current = branch["no"]
        require("cond" not in current, "额外事件段 "+title)
        for k in keys:
            paths[k] = (next(i for i,(item,_) in enumerate(plans) if item==k), addresses)
        outer += "/cond/no"
        condition = row["no"]
    require(set(paths) == set(events), "缺段 "+str(set(events)-set(paths)))
    nested = {"MZ.E11":["MZ.E10","MZ.E5"], "AHR.E7":["AHR.E1","AHR.E5","AHR.E9"]}
    calls = atom(resolve(f["G8.单轨"], "/body/bin/x/cond/test/bin/x/lit/v"))
    require(Counter(calls) == Counter((k,target) for k,targets in nested.items() for target in targets),
            "嵌套授权")
    for key, targets in nested.items():
        actual = [v["v"]["key"]["value"] for _,tag,v in walk(f["G8."+names[key]+"/1"]["body"])
                  if tag == "lit" and v["v"].get("key",{}).get("sort") == "事件"]
        require(Counter(actual) == Counter(targets), "调用目标 "+key)
    for title, area in [("医院事故","医院"),("恐怖袭击","都市")]:
        args = [v["arg"] for _,tag,v in walk(f["G8."+title+"/1"]["body"])
                if tag == "call" and v["key"] == "G10.区域"]
        require(len(args) == 1 and resolve(args[0],"/bin/x/lit/v/key") == {"sort":"区域","value":area},
                "G10 区域错绑 "+title)
    return paths


def conversion(f):
    # 转换卡一定来自本配置附参 t。制作时把复制后卡改为因果残片，答题时另认平民。
    def field(k):
        return {"field":{"view":"now","name":k}}
    def eq(x,y):
        return {"bin":{"op":"eq","x":x,"y":y}}
    def key(k,u):
        return {"lit":{"v":{"key":{"sort":k,"value":u}}}}
    def unary(op,x):
        return {"un":{"op":op,"x":x}}
    def var(k):
        return {"var":{"name":k}}
    def both(p,q):
        return {"cond":{"test":p,"yes":q,"no":{"lit":{"v":{"b":{"v":False}}}}}}
    module = eq(field("m"),key("模组","BTX+"))
    def chosen(a):
        return eq(field("extra.t"),unary("just",unary("fst",a)))
    make = resolve(f["F2.f₀"],"/body/fold/body/bin/y/un/x/bin/y/cond")
    require(make["test"] == both(module,chosen(var("复制后"))) and
            make["yes"]["bin"]["x"] == key("身份","因果残片"), "转换条件")
    other = resolve(f["G9.判定"],"/body/fold/body/cond/no/cond/yes/cond/no")
    require(other == both(module,both(chosen(unary("fst",var("答案"))),
                     both(eq(unary("snd",var("答案")),key("身份","平民")),{"lit":{"v":{"b":{"v":True}}}}))),
            "转换答题")
    return True


def check_static(req, old, data):
    raw = dict(data["constant"])
    expected = source_map(req,old,raw)
    with (home/"constant-paths.tsv").open(encoding="utf8",newline="") as f:
        rows = list(csv.reader(f,delimiter="\t"))[1:]
    require(rows == list(expected.values()), "静态表与实装不一致")
    forms = {x["key"]:x for x in data["formula"]}
    for name,title in [("rules","规则"),("identities","身份"),("incidents","事件")]:
        require(raw[name] == resolve(forms["F1."+title],"/body/fold/xs/lit/v"), "常量未装配 "+name)
    for name in ["actions","characters"]:
        require(any(tag == "lit" and v["v"] == raw[name] for f in forms.values() for _,tag,v in walk(f["body"])),
                "常量未引用 "+name)
    return expected


def add_group(links, group):
    common = set(links) & set(group)
    require(not common, "重复原键 "+str(sorted(common)[:3]))
    links.update(group)


def confirm(req, static, links, roots):
    require(len(req)==2477 and set(links).isdisjoint(static), "静态和计算重合")
    require(set(links)|set(static)==set(req),
            "缺项或多项 "+str(sorted((set(links)|set(static))^set(req))[:10]))
    for k,(terms,note) in links.items():
        require(note and terms is not None, "缺绑定 "+k)
        for t in terms.split():
            require(t in roots, f"未装配 {k} {t}")
        if req[k][0] in ("引用","常量字段") or re.match(r"^[A-Z+]+\.[RIE]\d+/", k):
            require(terms, "条目改说明 "+k)


def converted_sites(graph, links, data):
    # +配 在答题时直接读 t，在授牌时读复原提交的 roleMap。两种依赖要分别查。
    def reader(name,field):
        return ("now",field) in graph["式/"+name]["reads"]
    def calls(name,callee):
        return any(v[1] == callee for v in graph["式/"+name]["calls"])
    origin = links.get("+配",("",))[0].split()
    supplied = "F2.f₀" in origin and reader("F2.f₀","extra.t")
    init = next(n for n in data["node"] if n["key"] == "复原")
    role = dict(init["effect"]["pre"])["roleMap"]
    assigned = any(tag == "call" and v["key"] == "G5.重装" for _,tag,v in walk(role))
    views = {
        "制作": all(k in origin and calls("F2.Valid",k) and reader(k,"extra.t")
                  for k in ["F2.附参","F2.缺附参"]),
        "初态": supplied and calls("G5.初始身份","F2.f₀"),
        "前轮读取": supplied and calls("G5.重装","F2.f₀") and assigned and
                     all(reader("G6.授予",k) for k in ("roleMap","prevDead","prevLoc","prevTokens")),
        "+答": supplied and reader("G9.判定","extra.t") and calls("G9.判定","F2.f₀")
    }
    return [k for k,ok in views.items() if not ok]


def revised_bindings(data):
    """按 F4、G3、G7 和 AHR 核对实际装配的子式，不以整图一致替代实参核验。"""
    def field(name):
        return {"field":{"view":"now","name":name}}
    def key(kind,name):
        return {"lit":{"v":{"key":{"sort":kind,"value":name}}}}
    def equal(name,kind,val):
        return {"bin":{"op":"eq","x":field(name),"y":key(kind,val)}}
    def bit(b):
        return {"lit":{"v":{"b":{"v":b}}}}
    permission = bit(True)
    for test in [equal("phase","文本","5"),equal("m","模组","AHR"),field("called")]:
        permission = {"cond":{"test":test,"yes":permission,"no":bit(False)}}
    forms = {f["key"]:f["body"] for f in data["formula"]}
    controls = []
    for name,body in forms.items():
        if not name.startswith("G8.") or "/" not in name:
            continue
        for path,tag,v in walk(body):
            if tag == "field" and v["name"] == "phase":
                tail = "/test/cond/yes/cond/yes/cond/test/bin/x"
                require(path.endswith(tail),"事件权限位置 "+name)
                owner = resolve(body,path[:-len(tail)])
                require(owner["test"] == permission and owner["yes"] == key("席","J"),
                        "⑤傀儡 AI 权限 "+name)
                controls.append((name,owner))
    require(len({name for name,_ in controls}) == 33,"事件权限覆盖")
    for title,view in [("F4.冻结","frozen"),("F4.当前","now")]:
        require({v["view"] for _,tag,v in walk(forms[title]) if tag=="field"
                 and v["name"]=="settledLoc"} == {view},"公开实移差分 "+title)
    group = resolve(data["publish"][0],"/bind/body/bind/body/bin/x/bin/x/bind")
    test = resolve(group,"/x/fold/body/bin/y/cond/test/cond")
    require(atom(resolve(test,"/yes/bin/x/lit/v")) == ["盘面","揭示","主人公死亡","失败"]
            and resolve(group,"/body/cond/yes/un/x/bin/y/bin/x") == key("文本","同时"),
            "同批结果种类")
    writes = Counter()
    records = []
    for row in data["node"]:
        patch = dict(row["effect"]["patch"])
        name = row["key"].split("/")[0]
        if "settledLoc" in patch:
            writes[name] += 1
            loc = patch["settledLoc"]
            if name.endswith("提交"):
                require(resolve(loc,"/lit/v/many/xs")==[] and "loc" in patch,"实移收束 "+name)
            else:
                split = resolve(loc,"/bind/body/cond/no/cond")
                require(split["yes"]["call"]["key"]=="G2.直接" and "loc" not in patch,
                        "提前改动冻结位置 "+name)
                if name=="方向":
                    require(split["test"]==bit(True),"④实移必须先结清")
                else:
                    require(split["test"]["bin"]["op"]=="lt"
                            and resolve(split,"/test/bin/x/lit/v/n/v")==1,"多选跟随条件 "+name)
        if name in {"友好后段","友好续尾","妹妹外层续尾","友好完成","妹妹外层完成"}:
            require(not {"completed","friendUses"} & patch.keys(),"友好重复登记 "+name)
        if name=="拒绝判定":
            records.append(patch)
            for k in ["friendUses","completed"]:
                reg = patch[k]["cond"]
                require(reg["test"]==patch["沟通"]["cond"]["test"] and reg["yes"]==field(k)
                        and reg["no"]["bin"]["op"]=="append" and reg["no"]["bin"]["x"]==field(k),
                        "友好接受登记 "+k)
    require(writes=={"方向":1,"方向提交":2,"五强制":2,"五提交":2,"七段":18,"七提交":12}
            and len(records)==2,"实移或友好分支覆盖")
    return controls,records


def modules_negative(req, data, names, static, links, roots, graph):
    def must_fail(title, action):
        try:
            action()
        except (ValueError,KeyError,IndexError) as e:
            print("拒绝",title,str(e)[:120])
        else:
            raise AssertionError(title)
    controls,records = revised_bindings(data)
    # 深复制被替换的根，保留原始导出。
    def changed(tag,i,path,value):
        items = list(data[tag])
        items[i] = deepcopy(items[i])
        parent,key = path.rsplit("/",1)
        resolve(items[i],parent)[key] = value
        return {**data,tag:items}
    title,owner = controls[0]
    idx = next(i for i,form in enumerate(data["formula"]) if form["key"]==title)
    path = next(p for p,t,v in walk(data["formula"][idx]) if t=="cond" and v is owner)
    must_fail("⑤傀儡 AI 改席",lambda: revised_bindings(changed("formula",idx,
        path+"/cond/yes/lit/v/key/value","0")))
    idx = next(i for i,n in enumerate(data["node"]) if n["key"]=="拒绝判定")
    col = next(i for i,pair in enumerate(data["node"][idx]["effect"]["patch"]) if pair[0]=="friendUses")
    must_fail("拒绝误耗次",lambda: revised_bindings(changed("node",idx,
        f"/effect/patch/{col}/1/cond/yes",records[0]["friendUses"]["cond"]["no"])))
    f = {d["key"]:d for d in data["formula"]}
    def exchange():
        changed = {**data, "formula":list(data["formula"])}
        for a,b in (("医院事故","恐怖袭击"),("恐怖袭击","医院事故")):
            original = f["G8."+a+"/1"]
            i = data["formula"].index(original)
            changed["formula"][i] = dict(original,body=f["G8."+b+"/1"]["body"])
        event_plan(names, changed)
    def swap():
        changed = {**data, "formula":list(data["formula"])}
        row = deepcopy(f["G8.分量"])
        resolve(row,"/body/cond/yes/cond/yes/call/arg/var")["name"]="累计.当事序"
        changed["formula"][data["formula"].index(f["G8.分量"])] = row
        event_plan(names,changed)
    def delete():
        changed = dict(f)
        changed["F2.f₀"] = deepcopy(f["F2.f₀"])
        resolve(changed["F2.f₀"],"/body/fold/body/bin/y/un/x/bin/y/cond")["test"] = {"lit":{"v":{"b":{"v":False}}}}
        conversion(changed)
    def absent():
        changed = dict(links)
        del changed["WM/162.6"]
        confirm(req,static,changed,roots)
    def alias():
        altered = dict(req)
        k = "BTX+.I9/引式"
        altered[k] = list(altered[k])
        altered[k][3] = "FS.I6"
        link_modules.table_links(altered)
    must_fail("医院与都市互换",exchange)
    must_fail("段实参",swap)
    must_fail("删除实际转换",delete)
    must_fail("删除 WM 发狂原键",absent)
    must_fail("漏一级引用",alias)
    must_fail("重复一项",lambda: add_group(dict(links),{"G8/77.1":links["G8/77.1"]}))
    must_fail("有效条目标成说明",lambda: confirm(req,static,{**links,"MC.E11/效果1":("","说明")},roots))
    for decision in ["Q1","Q2","Q3"]:
        altered = dict(links)
        del altered[decision]
        must_fail("裁定缺项 "+decision,lambda: confirm(req,static,altered,roots))
    missing = dict(links)
    del missing["+配"]
    lost = converted_sites(graph,missing,data)
    require(lost == ["制作","初态","前轮读取","+答"],"未检出转换依赖")
    print("拒绝 删除 +配，失去依据",lost)
    changed = dict(data,formula=[x for x in data["formula"] if x["key"] != "G10.区域"])
    must_fail("删除区域死亡式",lambda: inspect(changed))



query = ["FS.I6/能力1","BTX.I8/能力1","BTX+.I9/能力1","G2.相容"]
public = ["F4.公开日历","F4.公开事件","F4.公开身份","F4.公开规则","F4.秘密许可"]
metadata = "构造或定理"


def addresses(graph, data):
    context = defaultdict(list)
    for addr in graph:
        name = addr[2:] if addr.startswith("式/") else addr.split("/")[3] if addr.startswith("节点/") else addr
        context[name].append(addr)
        if addr.startswith("节点/"):
            context["/".join(addr.split("/")[3:])] = list(dict.fromkeys(
                context["/".join(addr.split("/")[3:])] + [addr]))
    closure = {}
    def traverse(k, active=()):
        if k in closure:
            return closure[k]
        require(k not in active,"自引用 "+k)
        result = {k}
        for _,target,_ in graph[k]["calls"]:
            result.update(traverse("式/"+target,active+(k,)))
        closure[k] = result
        return result
    entry = {k for k in graph if not k.startswith("式/")}
    roots = [r["root"] for r in data["initial"][0]] + ["F2.Valid"] + public
    normal = set().union(*(traverse(k) for k in entry), *(traverse("式/"+k) for k in roots))
    aux = set().union(*(traverse("式/"+k) for k in query))-normal
    for name,rows in list(context.items()):
        context[name] = [k for k in rows if k in normal or k in aux]
        if not context[name]:
            del context[name]
    return context, closure, normal, aux


def coordinate(req, key):
    # 位置与事实字段（或原稿分句号）独立于实装地址，共享子式可有多个调用实例。
    source = req[key][1]
    return source+"#"+key.split("/")[-1]


def load_links(req):
    import link_flow
    import link_friendly
    links = {}
    for group in (link_flow, link_friendly, link_modules):
        add_group(links, group.links(req))
    for k in query[:3]:
        site,note = links[k]
        links[k] = site+" "+k,note+"，另有协议独处查询"
    # G4 的同一触发/提交关系在各段都有各自的装配点。孤守等重复段号在
    # addresses 中由基名展开，死时来源与内外帧有独立的权限定点。
    deaths = ["任意死时","友好死时","妹妹外层死时","异界死时","七死时","九附身死时","九强制死时"]
    timing = {
        "G4/81.2": deaths,
        "G4/82.2": [d+"提交" for d in deaths],
        "G4/82.3": [d+s for d in deaths for s in ("尾","再")],
        "G4/84.1": ["余段复核","尸密","七返回","七续","友好续行","友好续成","妹妹外层续成"],
        "G4/84.2": ["任意完成","任意完成后","尸密尾","九强制完成","九完成后","七完成后",
                    "七愚者尾","日末完成","日末完成后","轮初附身完成","友好完成","妹妹外层完成"],
        "G4/86.1": ["轮初尾","轮初附身尾","感应尾","方向尾","增加尾","减少尾","五尾","六尾","调槽尾",
                    "复活尾","御神木尾","友好巫师提交","妹妹外层巫师提交","友好续尾","妹妹外层续尾",
                    "九日槽尾","九附身尾","事件尾提交","事件尾完成"],
        "G4/86.2": ["轮初步尾","五步尾","六步尾","任意步尾","七步尾","事件步尾","九步尾","九前步尾","日末步尾"],
        "G4/88.7": [s+t for s in ("友好","妹妹外层") for t in ("触发增加","触发死亡","续提交")],
        "G4/88.9": ["友好返回","妹妹外层返回","妹妹内调","七调用","七返回"],
    }
    for k, extra in timing.items():
        terms,note = links[k]
        links[k] = link_modules.unique_paths([terms]+extra), note
    return links


def check_graph(data,sha):
    saved = json.loads((home/"expression-graph.json").read_bytes())
    require(sha == saved["export"], "实装摘要漂移，须先确认新包再复核图")
    graph,reverse = inspect(data)
    require(digest(graph) == digest(saved["graph"]) and digest(reverse) == digest(saved["reverse"]),
            "根、调用点、参数、字段或反向路径漂移")
    return graph


def proof(roots):
    # 标明基础性质。下列证明不等于相应事实条文正确性。
    common = ["Rule.read_scope", "Rule.read_frame"]
    if "七段" in roots or any(t.startswith("G8.") and "/" in t for t in roots):
        common.append("Rule.Ledger.event_issued")
    if not roots:
        return "见构造或定理栏"
    return " ".join(common)


def classify(key, terms, req):
    kind = req[key][0]
    if kind == "引用":
        return "分句引用"
    if kind == "常量字段" and terms:
        return "特性条件"
    if not terms:
        return metadata
    if any(t in query[:3] for t in terms):
        return "规则及协议查询"
    return "共式" if len(set(terms)) == 1 else "组合"


def make_index(req, old, graph, static, links, context, closure, event_bind):
    out = io.StringIO(newline="")
    writer = csv.writer(out, delimiter="\t",lineterminator="\n")
    writer.writerow(["原键","原类","勘误前","勘误后","对应方式","原位置及字段","原文摘要",
                     "直接读取的实装根或常量坐标","调用闭包摘要","实参或构造依据","引用链","段列行号（零起）","性质范围"])
    reverse = defaultdict(set)
    origins = {}
    packets = {}
    kinds = Counter()
    for key,meta in req.items():
        loc = coordinate(req,key)
        require(loc not in origins, "原位置不唯一 "+loc)
        origins[loc] = key
        chain = ""
        stage = ""
        if key in static:
            row = static[key]
            addr = row[4]
            kind,note = "静态值",row[5]
            paths = [addr]
            footprint = row[6]
            evidence = "source_values.source_map"
            reverse[addr].add(loc)
        else:
            text, note = links[key]
            roots = text.split()
            kind = classify(key,roots,req)
            paths = list(dict.fromkeys(k for root in roots for k in context[root]))
            scope = set().union(*(closure[k] for k in paths))
            packet = tuple(sorted(scope))
            if packet not in packets:
                packets[packet] = digest([(k,graph[k]["digest"]) for k in packet])
            footprint = packets[packet] if paths else ""
            evidence = proof(roots)
            for k in scope:
                reverse[k].add(loc)
            if re.match(r"^[A-Z+]+\.[RIE]\d+/",key):
                name = key.split("/")[0]
                chain = " → ".join(link_modules.chain(name))
                if name in event_bind:
                    stage = event_bind[name][0]
        kinds[kind] += 1
        writer.writerow([key,meta[0],old[key][1],old[key][2],kind,loc,digest(meta),
                         " ".join(paths),footprint,note,chain,stage,evidence])
    for addr, locations in reverse.items():
        require(all(coordinate(req,origins[l]) == l for l in locations), "反查错位 "+addr)
    return out.getvalue(), {k:sorted(origins[l] for l in locs) for k,locs in reverse.items()}, kinds


def summary(graph, reverse, normal, aux):
    # 输出实际程序未使用的对照式、未登记的入口，与仅作数学构造说明的键分开。
    missing = sorted(normal-set(reverse))
    probes = sorted(set(graph)-normal-aux)
    counts = {"入口闭包":len(normal),"辅助查询另用":len(aux),"未调用对照式":probes,"未绑定入口":missing}
    print("根覆盖",len(normal)-len(missing),"/",len(normal),"辅助查询",len(aux),"对照式",len(probes))
    if missing:
        print("实装根未绑定",missing)
    return counts


def dump_reverse(needle, reverse, data, key=None):
    # 反查支持式的任意 JSON 子路径。路径在实际值中不存在时不得退化到整根。
    by_name = expressions(data)
    matches = [p for p in reverse if needle == p or needle.startswith(p+"/")]
    require(matches, "实装地址未找到 "+needle)
    root = max(matches,key=len)
    if root in by_name:
        selected = resolve(by_name[root],needle[len(root):])
    else:
        parent,path = root.split("/",1)
        selected = resolve(dict(data["constant"])[parent],"/"+path+needle[len(root):])
    print("根",root,"节点摘要",digest(selected))
    if key is not None:
        require(key in reverse[root],"该原键不含实装地址 "+key+" "+needle)
        print("实例",key,"子路径",needle)
    else:
        for k in reverse[root]:
            print(k)


def module_index(req, names, links, context, event_bind):
    _,table = link_modules.entries(req)
    require(len(names)==306 and set(names)==set(table),"九配置条目集")
    stream = io.StringIO(newline="")
    writer = csv.writer(stream,delimiter="\t",lineterminator="\n")
    writer.writerow(["条目","标题","沿用链","段数","逐项义务","装配入口"])
    for k,name in names.items():
        base,rows = table[k]
        segments = len(event_bind[k][1]) if k in event_bind else ""
        notes = [note for note,_ in rows]
        if not rows:
            notes = ["槽及人数" if ".R" in k else "身份及特性"]
        paths = [base]
        paths += [t for key,(t,_) in links.items() if key.startswith(k+"/")]
        roots = list(dict.fromkeys(a for term in paths for x in term.split() for a in context[x]))
        writer.writerow([k,name," → ".join(link_modules.chain(k)),segments,"、".join(notes)," ".join(roots)])
    return stream.getvalue().encode()


def build(options):
    req,old = locked()
    data,sha = export()
    graph = check_graph(data,sha)
    static = check_static(req,old,data)
    names,_ = link_modules.entries(req)
    event_bind = event_plan(names,data)
    conversion({r["key"]:r for r in data["formula"]})
    context,closure,normal,aux = addresses(graph,data)
    links = load_links(req)
    confirm(req,static,links,context)
    require(not converted_sites(graph,links,data),"转换缺依赖")
    index,reverse,kinds = make_index(req,old,graph,static,links,context,closure,event_bind)
    report = summary(graph,reverse,normal,aux)
    print("原键",len(req),"静态",len(static),"动态及构造",len(links),"步骤",sum(len(x[1]) for x in event_bind.values()))
    print("分类",dict(kinds))
    if options.reverse:
        dump_reverse(options.reverse, reverse, data, options.key)
    if options.key:
        require(options.key in req,"非原始键 "+options.key)
        print(next(row for row in index.splitlines() if row.split("\t")[0]==options.key))
        if options.key.split("/")[0] in event_bind:
            print("G8.分量中的实参地址",event_bind[options.key.split("/")[0]])
    modules_negative(req,data,names,static,links,context,graph)
    modules = module_index(req,names,links,context,event_bind)
    rows = home/"module-index.tsv"
    dest = home/"binding-index.tsv"
    manifest = home/"binding-scope.json"
    report.update({"导出":sha, "原键":len(req), "登记前待核":sum(v[1]!="已登记" for v in old.values()),
                   "勘误后待核":sum(v[2]!="已登记" for v in old.values()), "分类":dict(kinds),
                   "索引摘要":digest(index.encode()),"反查摘要":digest(reverse)})
    require(not report["未绑定入口"],"有未反查的实装入口")
    if options.record:
        rows.write_bytes(modules)
        dest.write_bytes(index.encode())
        manifest.write_text(json.dumps(report,ensure_ascii=False,sort_keys=True,indent=2)+"\n",encoding="utf8")
    require(dest.read_bytes() == index.encode(), "已审索引漂移")
    require(json.loads(manifest.read_bytes()) == report, "反查或范围漂移")
    require(rows.read_bytes() == modules,"条目索引漂移")
    print("来源、实装及反查表一致",sha)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--record", action="store_true")
    parser.add_argument("--key")
    parser.add_argument("--reverse")
    build(parser.parse_args())

