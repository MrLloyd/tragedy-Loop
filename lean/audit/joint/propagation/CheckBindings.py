"""从原条目、实参和表达式调用反查生产读点。仅在验收侧执行。"""
from collections import Counter, defaultdict
from functools import cache
import json
import subprocess
import sys

from ReviewIndex import HERE, ROOT, ALG, EXE, INV, sha, require, table, collect, assign, source_graph


def evidence():
    sources = collect()
    skills = assign(sources)
    old = json.loads((HERE/"ReviewIndex-e788.json").read_bytes())
    require(old["sources"] == sources, "原件或逐项数学证明变化")
    graph, nodes, raw, digest = source_graph()
    require(old["graph"] == digest, "正向表达式变化")
    for file in ("bindings.py", "witnesses.py"):
        subprocess.run([sys.executable, "-B", "-X", "utf8", ALG/file], cwd=ROOT, check=True)

    @cache
    def closure(key):
        return {key}.union(*(closure("式/"+name) for _,name,_ in graph[key]["calls"]))

    via = defaultdict(list)
    for k in ["发布", "式/F2.Valid", "式/G5.初槽", "式/G5.领地", "式/G5.初始身份",
              "式/F4.公开日历", "式/F4.公开事件", "式/F4.公开身份", "式/F4.公开规则",
              "式/F4.秘密许可", *(n for n in nodes.values() if n in raw)]:
        for item in closure(k):
            via[item].append(k)
    require(set(via) == raw, "域内调用有遗漏")
    cases = list(table(ALG/"binding-index.tsv"))
    witnesses = list(table(ALG/"witness-index.tsv"))
    checks = {}
    for line, (row, w) in enumerate(zip(cases, witnesses, strict=True), 2):
        key = row["原键"]
        require(w["原键"] == key and key not in checks and w["实际运行或证明入口"], key)
        prior = old["addresses"][key]
        require(prior["binding"] == prior["witness"] == line, key)
        if row["对应方式"] in ("静态值", "构造或定理"):
            roots = []
        else:
            roots = row["直接读取的实装根或常量坐标"].split()
            require(roots and all(r in graph for r in roots), key)
            require(bool(set(roots) & raw) == (prior["seen"] != "域外或辅助"), key)
            require(row["实参或构造依据"], key)
        checks[key] = [line,w["证据类型"],[r for r in roots if r in via],
                       [r for r in roots if r not in via]]
    require(set(checks)==set(old["addresses"]) and set(skills)<=set(checks), "绑定差集")
    files = [ALG/x for x in ("binding-index.tsv","witness-index.tsv","expression-graph.json")]
    files += [HERE/"ReviewIndex-e788.json", HERE/"CheckBindings.py", EXE]
    files += [ROOT/"Protagonist"/(m+".lean") for m in (
        "Schedule","Receipt","ActionRaw","EffectSupport","Interval","FourthArguments",
        "FourthModule","Frontier","CastStage","EntryCoverage")]
    return {"摘要": {p.relative_to(ROOT).as_posix():sha(p) for p in files},
            "证据类型": Counter(x[1] for x in checks.values()),
            "列": ["绑定与见证行号","正向证据","域内根","其他根"],
            "原键": checks, "根到全部调用入口":dict(sorted(via.items()))}


if __name__=="__main__":
    result = evidence()
    print(result["证据类型"])
    with (HERE/sys.argv[1]).open("x", encoding="utf8", newline="\n") as out:
        json.dump(result,out,ensure_ascii=False,separators=(",",":"))
        out.write("\n")
