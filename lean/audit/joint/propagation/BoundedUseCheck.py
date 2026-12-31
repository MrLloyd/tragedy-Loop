"""从原卡与逐号证明反查真实标签、同帧读点与公开效果。验收端专用。"""
from collections import Counter
import json
import re
import sys
from pathlib import Path

from BoundedUseTrace import EXPECTED, EXE, HERE, INPUT, require, sha, snapshot
from ReviewIndex import FACTS, MODULES, assign, collect, source_graph, unique


def catalogue():
    lines = collect()
    proofs = assign(lines)
    facts = {}
    for key, info in lines.items():
        if info["kind"] != "characters" or info["scope"] == "域外":
            continue
        path = FACTS / "data/characters" / (info["uid"] + ".json")
        items = json.loads(path.read_bytes())["fields"].get("友好能力", [])
        for i, item in enumerate(items, 1):
            facts[f"{key}/{i}"] = [item["threshold"], item.get("oncePerLoop", False),
                                  info["uid"], proofs[f"{key}/能力{i}"]]
    src = (HERE / "ActionMatrix.lean").read_text("utf8").split("def expected")[0]
    pairs = re.findall(r'\("([^"]+)",\[([^\]]+)\]\)', src)
    test = unique((f"K.{a}/{i}", [int(n), once == "true"]) for a, xs in pairs
                  for i, (n, once) in enumerate(re.findall(r'\((\d+),(true|false)\)', xs), 1))
    require(len(test) == len(proofs) == 46 and test == {k:v[:2] for k,v in facts.items()},
            "原卡、能力号、阈值或轮限不同")
    return facts


def key(k, value):
    return {"key": {"value": value, "sort": k}}


def pair(x, y):
    return {"pair": {"x": x, "y": y}}


def declaration(row, terms):
    _, _, mode, values, changes, denied, _, _ = row
    label, = values
    item = label["pair"]
    require(item["x"] == key("文本", "友好"), "非声明")
    actor, number, zone, later, *args = [v["key"]["value"] for v in item["y"]["many"]["xs"]]
    owner, = json.loads(mode.removeprefix("Rule.Machine.Mode.pick "))
    param = pair(key("席", owner), pair(pair(key("卡", actor), {"n":{"v":int(number)}}),
                                       key("区域", zone)))
    require(["G7.参数", param] in terms and "0/friendUses" in terms and
            "activeUse" in changes and denied == 4, (actor, number, "域或发布"))
    return f"K.{actor}/{number}", [owner, zone, later, *args]


def local_route(skill):
    submit = {"K.异界人/1":215, "K.异界人/2":212}.get(skill, 203)
    tail = {"K.妹妹/1":[205,201,202,203,204,218], "K.AI/1":[303,310,311,314],
            "K.仙人/1":[211,212,213], "K.学者/1":[210,231,232],
            "K.情报商/1":[208], "K.UP主/1":[209]}.get(skill)
    return [200,201,202,submit,204] + ([227,*tail,228,229,230] if tail else []) + [218,48]


def challenge():
    index = json.loads((HERE / "ReviewIndex-e788.json").read_bytes())
    path = HERE / "ReviewEdges-e788.json"
    require(sha(path) == index["trace"], "旧索引与轨迹不合")
    data = json.loads(path.read_bytes())
    common = [k for k,v in index["addresses"].items() if k.startswith("K.") and "/能力" in k
              and v.get("sample") == ["step","AHR",33,"式/G7.可声明"]]
    end, = [row for row in data["edges"]["AHR"] if row[0] == 33]
    require(len(common) == 36 and end[3][0]["pair"]["x"] == key("文本","结束")
            and any(data["index"][i][0] == "G7.可声明" for i in end[6]), "共同根反例变化")
    try:
        declaration(end, [data["index"][i] for i in end[6]])
    except RuntimeError as error:
        require(str(error) == "非声明", error)
    else:
        raise RuntimeError("结束误计为友好")
    print("仅同根的结束标签",len(common),"项均不计作声明")


def check(path, archived=False):
    facts = catalogue()
    data = json.loads(path.read_bytes())
    require(data["executable"] == EXPECTED, "非 E788 取证")
    if archived:
        require(sha(path) == "4f69ddcb558e76cab9154e16d24bef3fe6014659aabe2c7cb2d080be4106ec7a"
                and all(k == "reviewStamp" or sha(HERE / k) == v for k,v in data["manifest"].items()),
                "原档或探针已变")
        print("仅复核存档，不签当前链接对象")
    else:
        require(sha(EXE) == EXPECTED and data["manifest"] == snapshot(),
                "程序、链接对象、验收输入或探针已变")
    challenge()
    actual = unique((j["name"],(j["config"]["m"],len(j["labels"])))
                    for j in map(json.loads, INPUT.read_bytes().splitlines()))
    expected = {m + "/" + k for m in MODULES for k in facts}
    require(set(data["edges"]) == set(data["access"]) == expected | set(actual), "组名差异")
    graph, nodes, _, digest = source_graph()
    report = dict(trace=sha(path), graph=digest, skills=facts, local={}, actual={})
    stats = Counter()
    for name, group in data["access"].items():
        rows = data["edges"][name]
        module, points = group["module"], group["points"]
        local = name in expected
        if local:
            m, skill = name.split("/", 1)
            require(m == module and group["kind"] == "局部" and not any(group["audit"])
                    and points == local_route(skill), (name, points))
        else:
            require(group["kind"] == "实录" and (module, len(rows)) == actual[name], name)
        terms, calls, visits = [], [], []
        for i, (row, pt, ok) in enumerate(zip(rows, points, group["audit"], strict=True)):
            step, node, mode, values, changes, deny, full, eff = row
            node_id = nodes[node]
            write = graph[node_id]["write"]
            order = iter(full)
            require(step == i+1 and int(node_id.split("/")[1]) == pt and eff
                    and set(changes) <= set(write["pre"] + write["patch"])
                    and all(t in order for t in eff), (name, step, "节点或实参次序"))
            ts = [data["index"][t] for t in eff]
            terms.append(ts)
            calls.append({t if isinstance(t,str) else t[0] for t in ts})
            stats[group["kind"]+"边"] += 1
            stats[group["kind"]+"拒旧"] += deny
            if pt in (53,200,205) and values[0]["pair"]["x"] == key("文本", "友好"):
                require(local or ok, (name, step, "受理"))
                k, params = declaration(row, ts)
                require(k in facts, k)
                visits.append([step,pt,k,params])
            if pt == 218:
                require({"0/activeUse","0/world"} <= calls[i], (name, step, "完成"))
        require([v[0] for v in visits] == [j for j,p in enumerate(points) if p == 201],
                (name, "声明与回应"))
        for visit in visits:
            j, pt, k, params = visit
            writes = set(rows[j][4])
            require({"0/activeUse","0/friendUses"} <= calls[j] and
                    ["G7.无视",key("卡",k[2:-2])] in terms[j], (name, j, "回应读点"))
            if "friendRejected" in writes:
                require(not local and module == "WM" and not {"friendUses","completed"} & writes
                        and points[j+1:j+3] == [48,200], (name, j, "拒绝耗次"))
                visit.append("拒绝")
                continue
            require({"friendUses","completed"} <= writes, (name,j,"未登记"))
            if "winners" in writes:
                require(not local and module == "LL" and points[j+1:] == [48], (name,j,"登记锁"))
                visit.append("登记锁")
                continue
            require(points[j+1] == 202 and "0/activeUse" in calls[j+1], (name,j,"发动"))
            submit = points[j+2]
            require(submit == {"K.异界人/1":215,"K.异界人/2":212}.get(k,203),
                    (name,j,"提交路径"))
            if submit == 203:
                require({"G7.增加","G7.扣除","G7.移动"} <= calls[j+1] and
                        {"0/adds","0/removes","0/moves","0/activeUse","G7.公开",
                         "G7.回手","G7.揭示记录"} <= calls[j+2], (name,j,"普通提交"))
            else:
                field = "revived" if submit == 212 else "frozenDeath"
                require(field in rows[j+1][4] and "0/"+field in calls[j+2] and
                        "dead" in rows[j+2][4], (name,j,"死复"))
            visit.append(submit)
        if local:
            require(visits[0][2] == skill and visits[0][3][0] == "0", (name,"错号"))
            if skill == "K.妹妹/1":
                require(visits[1][2] == "K.医生/1" and "outerUse" in rows[6][4]
                        and "0/outerUse" in calls[11], (name,"内调"))
            if skill == "K.AI/1":
                require("callTitle" in rows[5][4] and "0/callTitle" in calls[6] and
                        "eventTracks" in rows[6][4] and "0/eventTracks" in calls[7], name)
            if skill == "K.仙人/1":
                require("revived" in rows[6][4] and {"0/revived","0/adds"} <= calls[7] and
                        "dead" in rows[7][4] and "0/revived" in calls[8], name)
            if skill == "K.UP主/1":
                require(rows[6][3][0]["pair"]["x"] == key("文本","放弃") and rows[6][5] == 2,
                        (name,"后段空参回执"))
            if skill == "K.学者/1":
                require(visits[0][3][2] == "-1" and "0/activeUse" in calls[7]
                        and "meter" in rows[7][4] and "0/meter" in calls[8], name)
            if skill == "K.情报商/1":
                rule = module + (".R4" if module == "FS" else ".R6")
                require(visits[0][3][3:] == [rule] and rows[6][5] == 4, name)
            if module == "AHR":
                changed = [p for p,row in zip(points,rows) if "world" in row[4]]
                require(changed == ([311] if skill == "K.AI/1" else [218] if facts[skill][1]
                                    else []), (name,"世界",changed))
            if module == "LL":
                require("沟通" in rows[1][4] and "0/沟通" in calls[-1], (name,"沟通"))
            report["local"][name] = [visits,points,rows[2][4],rows[3][4],
                                     [row[0] for row in rows if row[5]]]
        else:
            if name == "13-WM-重试":
                require(rows[37][3] == rows[40][3] and
                        all("meter" in rows[i][4] for i in [38,41]), name)
            report["actual"][name] = [module,visits]
            stats.update(str(v[-1]) for v in visits)
    require(stats["拒绝"] == 2 and stats["登记锁"] == 1 and stats["203"] == 21 and
            stats["212"] == 2 and len(report["local"]) == 414, stats)
    report["stats"] = dict(stats)
    print(dict(stats))
    return report


if __name__ == "__main__":
    if sys.argv[1:] == ["--archive"]:
        result = check(HERE / "BoundedUse-e788.json", archived=True)
        require(result == json.loads((HERE / "BoundedUseCheck-e788.json").read_bytes()),
                "复算结果与逐组记录有差异")
    else:
        result = check(Path(sys.argv[1]))
        with Path(sys.argv[2]).open("x", encoding="utf8", newline="\n") as file:
            json.dump(result, file, ensure_ascii=False, separators=(",",":"))
            file.write("\n")
