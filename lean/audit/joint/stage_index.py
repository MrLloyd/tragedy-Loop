"""核对实际 Lean 来源表和受审表达图，按九配置装配入口产生覆盖清单。"""
from __future__ import annotations

import argparse
from collections import Counter
import csv
from functools import cache
import json
from pathlib import Path
import subprocess


HERE = Path(__file__).resolve().parent
ALG = HERE.parent / "algebra"
M = {"now": "今", "past": "史", "frozen": "冻"}
EXPECTED = dict(FS=21, BTX=33, MZ=36, MC=36, HSA=36, WM=36, AHR=36, LL=35)
EXPECTED["BTX+"] = 37


def require(x, label):
    if not x:
        raise ValueError(f"核对失败 {label}")


def save(write, name, rows):
    path = HERE / name
    content = "".join("\t".join(map(str, row)) + "\n" for row in rows)
    if write:
        path.write_text(content, encoding="utf8", newline="\n")
    else:
        require(content == path.read_text(encoding="utf8"), name)


def joined(fields):
    return " ".join(sorted(set(fields))) or "∅"


def audit(write):
    lean = json.loads(subprocess.check_output(
        ["lean", "--run", "audit/joint/StageIndex.lean"], cwd=HERE.parents[1]))
    graph = json.loads((ALG / "expression-graph.json").read_text(encoding="utf8"))["graph"]

    @cache
    def expand(k):
        reads = {f"{M[t]}/{field}" for t, field in graph[k]["reads"]}
        roots = {name for _, name, _ in graph[k]["calls"]}
        for child in list(roots):
            fields, called = expand("式/" + child)
            reads.update(fields)
            roots.update(called)
        return reads, roots

    definitions = dict(lean["library"])
    require(set(definitions) == {k[2:] for k in graph if k.startswith("式/")}, "正式库")
    for name, item in list(lean["library"]) + list(lean["casting"]):
        require(not item["unknown"], name)
        require((set(item["read"]), set(item["roots"])) == expand("式/" + name), name)

    pub, common = expand("发布")
    nodes = {}
    columns = ["入口", "守卫商议及域读", "写及出口读", "消息另读", "写入",
               "守卫商议及域调用", "写及出口调用", "消息另调用", "后继", "保守全域"]
    table = [columns, ["发布", "", "", joined(pub), "", "", "", joined(common), "", "否"]]
    for i, n in enumerate(lean["nodes"]):
        name = f"节点/{n['point']}/{i}/{n['key']}"
        nodes[name] = n
        own, called = expand(name)
        usage = [n[k] for k in ("offer", "action", "publish")]
        reads = [set(u["read"]) for u in usage]
        roots = [set(u["roots"]) for u in usage]
        require(set.union(*reads) == own | pub and set.union(*roots) == called | common, name)
        require(pub <= reads[-1] and common <= roots[-1], name + " 发布")
        writes = graph[name]["write"]
        require(set(n["writes"]) == set(writes["pre"] + writes["patch"]), name + " 写")
        reads[-1] -= pub
        roots[-1] -= common
        unknown = any(u["unknown"] for u in usage) or "*" in n["next"]
        table.append([name, *map(joined, reads), joined(n["writes"]), *map(joined, roots),
                      joined(n["next"]), "是" if unknown else "否"])
    require(set(nodes) == {k for k in graph if k.startswith("节点/")}, "控制点")

    # 独立从受审表达图的读集合反算固定点。动态后继始终视为任意来源。
    for field, actual in lean["fields"]:
        reach = {n["key"] for n in nodes.values() if field in n["writes"] or "*" in n["next"]}
        while True:
            dest = {k for k, n in nodes.items() if n["key"] in reach}
            reads = {r.split("/", 1)[1] for k in dest for r in expand(k)[0] | pub}
            more = {n["key"] for n in nodes.values()
                    if reach.intersection(n["next"]) or reads.intersection(n["writes"])}
            if any("*" in nodes[k]["next"] for k in dest):
                more.update(n["key"] for n in nodes.values())
            if more <= reach:
                break
            reach.update(more)
        require(reach == set(actual), field + " 反查")
    with (ALG / "module-index.tsv").open(encoding="utf8") as f:
        modules = list(csv.DictReader(f, delimiter="\t"))
    count = Counter(m["条目"].split(".")[0] for m in modules)
    require(count == EXPECTED and len(set(m["条目"] for m in modules)) == len(modules), count)
    by_module = [["条目", "标题", "沿用链", "式入口", "节点序号", "各入口合读（另含公共发布）",
                  "节点合写", "消息另读", "含保守全域"]]
    for m in modules:
        entry = m["装配入口"].split()
        calls = [k[2:] for k in entry if k.startswith("式/")]
        links = [k for k in entry if k in nodes]
        require(entry and len(calls) + len(links) == len(entry), m["条目"])
        reads = set.union(*(expand(k)[0] for k in entry))
        writes = {w for k in links for w in nodes[k]["writes"]}
        msg = {r for k in links for r in nodes[k]["publish"]["read"]} - pub
        wildcard = any("*" in nodes[k]["next"] for k in links)
        by_module.append([m["条目"], m["标题"], m["沿用链"], joined(calls),
                          " ".join(k.split("/")[2] for k in links) or "∅",
                          joined(reads), joined(writes), joined(msg), "是" if wildcard else "否"])
    save(write, "stage-nodes.tsv", table)
    save(write, "stage-modules.tsv", by_module)
    print(f"{len(definitions)} 式，{len(nodes)} 节点，{len(lean['fields'])} 反查闭包，"
          f"{len(modules)} 装配项，{dict(count)}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="重新生成两份清单")
    audit(parser.parse_args().write)
