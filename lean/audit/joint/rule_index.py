"""重取当前正向表达和只读事实。按原键、第五层行、调用点双向追踪。"""
from __future__ import annotations

import argparse
import csv
import hashlib
import io
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from collections import Counter, defaultdict

HERE = Path(__file__).resolve().parent
LEAN = HERE.parents[1]
ROOT = LEAN.parent
INV = ROOT / "docs/inverse"
MATH = ROOT / "docs/math/coverage"
FACTS = ROOT / "facts"
INDEX = HERE / "rule-index.tsv"
sys.path.insert(0, str(LEAN / "audit/algebra"))
import bindings
import link_modules
import sources

MODS = ("FS", "BTX", "BTX+", "MZ", "MC", "HSA", "WM", "AHR", "LL")
RIE = {"rules": "R", "identities": "I", "incidents": "E"}
COUNTS = dict(rules=103, identities=110, incidents=93, characters=43, actions=21, faq=479)
# FAQ 只定位证明中的关系。问答本身不是程序节点。
SITES = dict(C="F2.Valid", O="发布", P="G6.暗置 G6.翻开 G6.回收",
             A="G7.可声明 G7.无视 G12.J任意", E="七事件 G8.分量", T="轮末 事件尾 任意步尾")
CASES = dict(C="01/04/05", O="06/07", P="10–12", A="08/13", E="09/14/17", T="15–17")
THEOREMS = "forest_sound forest_complete forest_fast_complete forest_total"
LINK = re.compile(r"facts/data/(\w+)/([0-9a-f]{16})\.json")
KEY = re.compile(r"([A-Z]+\+?)\.([RIE][0-9]+)$")


def need(value, key):
    if not value:
        raise ValueError(f"规则索引不符 {key}")


def tables(path):
    for number, line in enumerate(path.read_text("utf8").splitlines(), 1):
        if line.startswith("|") and line.endswith("|"):
            yield number, line[1:-1].split("|")


def unique(items, label):
    result = {}
    for k, v in items:
        need(k not in result, f"{label}重复 {k}")
        result[k] = v
    return result


def facts():
    catalog = json.loads((FACTS / "data/catalog.json").read_bytes())
    need(catalog["priority"] == ["wiki", "lloyd", "ricardo"], "字段来源优先级")
    selected = unique(((r[0], r) for _, r in tables(MATH / "catalog.md")
                       if r[0] in MODS and len(r) == 8), "配置")
    need(set(selected) == set(MODS), "配置")
    scopes = {r[1] for r in selected.values()}
    for m, r in selected.items():
        k = LINK.search(r[2])[2]
        module = (FACTS / "data/modules" / f"{k}.json").read_bytes()
        need(hashlib.sha256(module).hexdigest()[:16] == r[-1] and
             json.loads(module)["title"] == r[1], m)
        counts = [sum(e["scope"] == r[1] and e["kind"] == t for e in catalog["items"]) for t in RIE]
        need(counts == list(map(int, r[3:6])), m)
    items = unique(((e["id"], e) for e in catalog["items"] if e["kind"] in COUNTS and
                    (e["kind"] not in RIE or e["scope"] in scopes)), "目录 ID")
    need(Counter(r["kind"] for r in items.values()) == COUNTS, "目录分类")
    refs = []
    for name in ("catalog", "sources"):
        for n, row in tables(MATH / f"{name}.md"):
            match = LINK.search("|".join(row))
            if not match or match[1] not in COUNTS:
                continue
            uid = match[2]
            raw = (FACTS / items[uid]["path"]).read_bytes()
            data = json.loads(raw)
            kind = data["kind"]
            sha = hashlib.sha256(raw).hexdigest()
            need(kind == match[1] and all(items[uid][k] == data[k]
                 for k in ("id", "scope", "title", "kind")), uid)
            need(data["provenance"] and all(v["provider"] in catalog["priority"]
                 for v in data["provenance"].values()), uid)
            if kind in RIE:
                m, ordinal = KEY.fullmatch(row[0]).groups()
                need(selected[m][1] == data["scope"] and ordinal[0] == RIE[kind]
                     and row[1] == data["title"] and sha[:16] == row[-1], row[0])
            elif kind == "faq":
                need(row[1] == data["scope"] and sha[:16] == row[-1] and
                     {"question", "answer"} <= data["provenance"].keys(), row[0])
            else:
                need(row[0:2] == [data["title"], data["scope"]], uid)
            refs.append((uid, (data, row, sha, f"{name}.md:{n}")))
    refs = unique(refs, "数学出处")
    need(set(items) == set(refs), "原件与数学出处双向差集")
    return refs


def export():
    # 直接解释当前导出文件，避免把历史 expression-graph 或旧机器码当成本版。
    result = subprocess.check_output(["lean", "--run", "AlgebraSources.lean"], cwd=LEAN)
    data = defaultdict(list)
    for line in result.splitlines():
        tag, row = json.loads(line)
        data[tag].append(row)
    need(data["size"] == [[len(data["formula"]), len(data["node"])]], "导出截断")
    return data


def current(data):
    req, old = sources.locked()
    graph, _ = sources.inspect(data)
    static = bindings.check_static(req, old, data)
    names, _ = link_modules.entries(req)
    events = bindings.event_plan(names, data)
    bindings.conversion({r["key"]: r for r in data["formula"]})
    context, closure, normal, aux = bindings.addresses(graph, data)
    links = bindings.load_links(req)
    bindings.confirm(req, static, links, context)
    need(not bindings.converted_sites(graph, links, data), "BTX+ 转换")
    need(any("settledLoc" in node.get("write", {}).get("pre", []) +
             node.get("write", {}).get("patch", []) for node in graph.values()), "实移先发布")
    module = bindings.module_index(req, names, links, context, events)
    roots = {r["条目"]: r["装配入口"].split() for r in csv.DictReader(
        io.StringIO(module.decode("utf8")), delimiter="\t")}
    skills = Counter()
    for key, (sites, _) in links.items():
        parent, _, part = key.partition("/")
        if parent.startswith(("H.", "J.", "K.")):
            roots.setdefault(parent, []).extend(addr for term in sites.split() for addr in context[term])
            if part.startswith("能力"):
                skills[parent] += 1
    need(sum(skills.values()) == 46, "官方友好号")
    for v in SITES.values():
        need(all(k in context for k in v.split()), v)
    print(f"现行 {len(data['formula'])} 式，{len(data['node'])} 节点，"
          f"{len(req)} 原键，{len(static)} 静态绑定，{len(links)} 动态及构造，"
          f"{len(events)} 事件段列，表达摘要 {sources.digest(graph)}")
    return roots, context, static, skills, sources.digest(graph)


def rule_rows():
    rows = {}
    cover = unique(((r[0].split("]")[0][1:], r) for _, r in tables(INV / "rule-coverage.md")
                    if LINK.search("|".join(r))), "第五层目录")
    for m in MODS:
        for n, row in tables(INV / f"rule-{m}.md"):
            if not KEY.fullmatch(row[0]):
                continue
            key, ordinal = row[0], row[0].split(".")[1]
            ref = cover[key]
            need(key not in rows and key.startswith(m + ".") and
                 ref[0] == f"[{key}](rule-{m}.md#{ordinal})" and ref[1] in row[1]
                 and LINK.search(ref[2]).groups() == LINK.search(row[1]).groups()
                 and f'id="{ordinal}"' in row[1] and len(row) in (5, 7) and all(row), key)
            rows[key] = (n, row)
    need(set(cover) == set(rows), "第五层正反查差集")
    return rows


def check_rule(key, row, refs):
    uid = LINK.search(row[1])[2]
    need(refs[uid][1][0] == key, key)
    for k, token in (("MZ.E3", "已排黑猫替空"), ("BTX+.I6", "上轮活且 F≥2")):
        if key == k:
            need(token in "".join(row), k)
    return uid


def mutations(rows, refs):
    for key, before, after in (("MZ.E3", "已排黑猫替空", ""),
                               ("BTX+.I6", "上轮活且 F≥2", ""),
                               ("FS.E2", "af069c3bf2314730", "62be423c7130d75f")):
        row = [s.replace(before, after) for s in rows[key][1]]
        try:
            check_rule(key, row, refs)
        except ValueError:
            continue
        raise ValueError(f"未检出删改 {key}")
    print("保留键数的三项删改均被检出，原表未改写")


def build(refs, data):
    proof = (LEAN / "Protagonist/HistoryProof.lean").read_text("utf8")
    need(all(f"theorem {name} " in proof for name in THEOREMS.split()), "检查定理")
    roots, context, static, skills, graphsha = current(data)
    rows = rule_rows()
    mutations(rows, refs)
    checks = []
    counts = Counter()

    def add(uid, key, proof, scope, status, families, sample, statement):
        record, _, sha, source = refs[uid]
        counts[record["kind"], status] += 1
        active = status != "域外"
        if record["kind"] != "faq":
            need((key in static) == active, key)
            if active:
                need(static[key][5] == uid, key)
        nodes = list(roots.get(key, []))
        if active and record["kind"] != "faq":
            nodes.insert(0, "常量/" + static[key][4])
        if key == "K.住院患者":
            # 无专属能力，三项禁行经角色常量表传入 G2 通用实移。
            nodes.extend(context["G2.直接"])
        shared = []
        if active:
            need(families and set(families) <= set(SITES), key)
            for family in families:
                for term in SITES[family].split():
                    shared.extend(context[term])
        need(bool(nodes) == (active and record["kind"] != "faq") and bool(shared) == active, key)
        if not active:
            route = "域外，不增加约束"
        elif record["kind"] == "faq":
            route = "共式条件，非独立动作"
        elif families == "C":
            route = "制作或初盘不合排本支，相容保留"
        else:
            route = "合法域及回执冲突排本支，相容仅更新"
        if record["kind"] in RIE:
            conditions = statement[2:5] if len(statement) == 5 else statement[2:6]
        elif record["kind"] == "faq":
            conditions = statement[-1:]
        else:
            conditions = statement[2:]
        basis = re.sub(r"\[([^\]]+)\]\([^)]+\)", r"\1", " / ".join(conditions))
        digest = hashlib.sha256("|".join(statement).encode()).hexdigest()[:16]
        checks.append((key, uid, record["title"], scope, status, source, proof, digest,
                       families, route, basis, " ".join(dict.fromkeys(nodes)) or "—",
                       " ".join(dict.fromkeys(shared)) or "—",
                       "examine→begin?→forest→fits/exactView" if active else "—",
                       THEOREMS if active else "—", sample if active else "域外校验", sha[:16]))

    for key, (n, r) in rows.items():
        uid = check_rule(key, r, refs)
        m = key.split(".")[0]
        families = "".join(dict.fromkeys(re.findall(r"joint-rule-pruning\.md#([COPAET])", "|".join(r))))
        add(uid, key, f"rule-{m}.md:{n}", m, "适用", families, m, r)

    for n, row in tables(INV / "rule-cards.md"):
        m = LINK.search(row[0])
        if not m:
            continue
        kind, uid = m.groups()
        item, src, *_ = refs[uid]
        if kind == "characters":
            key = "K." + row[1]
            status = "域外" if "民间" in src[3] else "部分" if row[1] == "临时工？" else "适用"
            need(key == "K." + item["title"] and ("域外" in row[3]) == (status == "域外"), uid)
            if status != "域外":
                need(skills[key] == len(item["fields"].get("友好能力", [])), key)
            scope, families, sample = ("非制作" if status == "部分" else "九配置"), "CPAET", "04–05/08–13"
        else:
            key = row[1].replace(" ", ".")
            need(key == ("J." if item["scope"].startswith("剧作家") else "H.") + item["title"], uid)
            avail = {a["module"] for a in item["availability"]}
            status = "部分" if avail - set(MODS) else "适用"
            need(("部分" in row[2]) == (status == "部分"), key)
            scope, families, sample = row[2], "P", "01/10–12/15"
        add(uid, key, f"rule-cards.md:{n}", scope if status != "域外" else "民间",
            status, families if status != "域外" else "-", sample, row)

    for n, row in tables(INV / "rule-faq.md"):
        if not re.fullmatch("Q[0-9]{3}", row[0]):
            continue
        uid = LINK.search(row[1])[2]
        need(row[0] == refs[uid][1][0] and row[-1], row[0])
        status, families = row[4].split()
        sample = " ".join(f"{k}({CASES[k]})" for k in families if k in CASES)
        add(uid, row[0], f"rule-faq.md:{n}", row[3], status, families, sample, row)

    need(len(checks) == len(refs) == len({r[0] for r in checks}) and
         {r[1] for r in checks} == set(refs), "逐键双向差集")
    need({r[0] for r in checks if r[0].startswith("Q")} == {f"Q{i:03d}" for i in range(1, 480)}, "FAQ")
    for cat, numbers in {"faq": (432, 26, 21), "characters": (36, 1, 6), "actions": (16, 5, 0)}.items():
        need(tuple(counts[cat, k] for k in ("适用", "部分", "域外")) == numbers, cat)
    print(f"{len(checks)} 项双向差集为空，分类 {dict(counts)}")
    stream = io.StringIO(newline="")
    writer = csv.writer(stream, delimiter="\t", lineterminator="\n")
    writer.writerow(["键", "来源ID", "条目", "配置或条件", "范围", "数学出处", "逐条证明及反例",
                     "行摘要", "共式", "作用", "代入条件与保留依据", "当前装配入口", "共式核验点",
                     "联合检查", "定理", "复算组", "来源摘要"])
    writer.writerows(checks)
    return stream.getvalue(), graphsha


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="按当前已复核定义更新索引")
    parser.add_argument("--find", help="按原键、来源、式名或控制点反查已保存清单")
    args = parser.parse_args()
    if args.find:
        rows = [s for s in INDEX.read_text("utf8").splitlines() if args.find in s]
        need(rows, args.find)
        print(*rows, sep="\n")
        return
    os.chdir(LEAN)
    table, sha = build(facts(), export())
    stamp = HERE / "rule-graph.sha256"
    if args.write:
        INDEX.write_text(table, encoding="utf8", newline="\n")
        stamp.write_text(sha + "\n", encoding="ascii", newline="\n")
    need(INDEX.read_text("utf8") == table and stamp.read_text("ascii") == sha + "\n",
         "版本漂移，请先复查实装与证明")


if __name__ == "__main__":
    main()
