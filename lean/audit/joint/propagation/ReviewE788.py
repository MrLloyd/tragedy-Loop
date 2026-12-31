"""对同一版已保存的求值序列作只读交叉审查。每个定位都回指样本和原始读取下标。"""
from collections import Counter, defaultdict
from hashlib import sha256
import argparse
import json
from pathlib import Path
import re

from ReviewFault import EXE, HERE, require, sha
from ReviewIndex import ALG, MODULES, source_graph, table
from ReviewConstruction import SEATS, samples

VERSION = "e7888239558c5835a0f2caeadc4f8fe09cbe66ad30e8ac4dd11ec2e8871dfb2d"
STAGES = ("效果式", "原串式", "正式式", "节点")
SCOPES = ("实录", "合法原串", "非法原串", "未全受理", "局部")
ORDER = ["实录/效果式", "合法原串/原串式", "非法原串/原串式", "实录/正式式", "实录/节点"]
ORDER += [s+"/"+k for s in ("未全受理","局部") for k in ("效果式","正式式","节点")]
STATIC = {"静态值", "域外或辅助", "构造或定理"}


def recorded(files, name):
    path = HERE / (name + ".json")
    files[path.name] = sha(path)
    data = json.loads(path.read_bytes())
    if "executable" in data:
        require(data["executable"] == VERSION, name)
    return data


def expanded(include_bounded):
    require(sha(EXE) == VERSION, "入口摘要不符")
    files = {p.name: sha(p) for p in
             (Path(__file__), HERE/"ReviewConstruction.py", HERE/"ReviewIndex.py",
              ALG/"binding-index.tsv", ALG/"witness-index.tsv")}
    log = recorded(files, "ReviewEdges-e788")
    q = recorded(files, "ReviewIndex-e788")
    cons = recorded(files, "ReviewConstruction-e788")
    graph, nodes, raw, digest = source_graph()
    require(q["graph"] == digest and q["trace"] == files["ReviewEdges-e788.json"], "图或轨迹不一致")
    require(set(q["roots"]) == set(graph) and set(log["edges"]) == MODULES, "根或配置不全")
    found = defaultdict(dict)
    counts = Counter()
    cases = {}

    def add(root, module, scope, stage, locator):
        require(root in graph and module in MODULES, (root, module))
        require(scope in SCOPES and stage in STAGES, (scope, stage))
        found[root].setdefault((module, scope + "/" + stage), locator)
        counts[(scope, stage)] += 1

    def edges(data, name):
        idx = data["index"]
        for key, values in data["edges"].items():
            extra = name != "ReviewEdges"
            meta = data["access"][key] if extra else {}
            module = meta["module"] if extra else key
            if extra:
                require(len(meta["audit"]) == len(meta["points"]) == len(values), ("受理列宽",key))
            for pos, (i, node, _, _, _, _, full, early) in enumerate(values):
                row = [name,key,pos,i]
                scope = "实录"
                if extra:
                    require(i == pos+1 and meta["kind"] in ["实录","局部"] and
                            meta["points"][pos] == int(nodes[node].split("/")[1]), row)
                    if meta["kind"] == "局部":
                        scope = "局部"
                    elif not meta["audit"][pos]:
                        scope = "未全受理"
                cases.setdefault((name,key),Counter())[scope] += 1
                reader = iter(full)
                require(all(x in reader for x in early), ("提前序列非原步子序",row))
                add(nodes[node],module,scope,"节点",row)
                for stage, cols in (("效果式",early),("正式式",full)):
                    for seq, ix in enumerate(cols):
                        if isinstance(idx[ix],list):
                            add("式/"+idx[ix][0],module,scope,stage,[*row,seq,ix])

    edges(log, "ReviewEdges")
    inputs = list(samples())
    wire = b"".join(json.dumps(s,ensure_ascii=False).encode()+b"\n" for s in inputs)
    require(sha256(wire).hexdigest()==cons["sample"] and cons["probeEqual"],"原串样本差异")
    for i, (row, sample) in enumerate(zip(cons["rows"],inputs,strict=True)):
        require(row["name"]==sample["name"] and set(row["trace"])==set(SEATS), i)
        for seat, values in row["trace"].items():
            for pos, ix in enumerate(values):
                item = cons["index"][ix]
                if isinstance(item,list):
                    where = "合法原串" if sample["legal"] else "非法原串"
                    add("式/"+item[0],sample["candidate"]["m"],where,"原串式",
                        ["ReviewConstruction",i,seat,pos,ix])
    if include_bounded:
        extra = recorded(files, "BoundedUse-E788")
        require(extra.get("executable")==VERSION and set(extra["access"])==set(extra["edges"]) and
                Counter(v["kind"] for v in extra["access"].values())=={"实录":27,"局部":414},
                "有界样本或程序摘要不符")
        edges(extra, "BoundedUse")

    def classify(roots, module):
        available = {}
        for root in roots:
            for (m,stage), locator in found[root].items():
                if module in MODULES and module != m:
                    continue
                available.setdefault(stage,[root,m,locator])
        if not available:
            return {"seen":"未触达"}
        visits = {k:available[k] for k in ORDER if k in available}
        return {"seen":next(iter(visits)), "at":visits}

    roots = {r:classify([r],None) for r in sorted(raw)}
    bindings = {}
    for number, row in enumerate(table(ALG/"binding-index.tsv"),2):
        key = row["原键"]
        prior = q["addresses"][key]
        require(prior["binding"]==number and key not in bindings, key)
        if prior["seen"] in STATIC:
            target = {"seen":prior["seen"]}
        else:
            target = classify(row["直接读取的实装根或常量坐标"].split(), re.split(r"[./]",key)[0])
        bindings[key] = target
    require(set(bindings)==set(q["addresses"]), "漏绑定")
    require(sha(EXE)==VERSION, "复核期间版本变化")

    def status(rows):
        by = defaultdict(list)
        for key, record in rows.items():
            by[record["seen"]].append(key)
        result = {"counts":{k:len(v) for k,v in by.items()}, "keys":dict(by)}
        # 有共同根只是定位。实际执行的正向表达式也不能算提前式。
        split = defaultdict(list)
        for k, r in rows.items():
            at = r.get("at",{})
            stage = r["seen"]
            if stage in STATIC:
                group = "其余"
            elif "实录/效果式" in at:
                group = "命中提前效果"
            elif "合法原串/原串式" in at or "非法原串/原串式" in at:
                group = "命中原串提前检查"
            elif "实录/正式式" in at:
                group = "正式调用无提前式"
            elif "实录/节点" in at:
                group = "仅同节点"
            elif at:
                group = "仅未全受理或局部"
            else:
                group = "未触达"
            split[group].append(k)
        result["levels"] = {k:len(v) for k,v in split.items()}
        require(sum(result["levels"].values())==len(rows),"汇总不平")
        return result

    return dict(executable=VERSION, files=files, graph=digest,
                samples={k+"/"+x:dict(v) for (k,x),v in cases.items()},
                calls={k+"/"+x:n for (k,x),n in counts.items()},
                roots=status(roots), bindings=status(bindings),
                rootReads=roots, bindingReads=bindings)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--bounded", action="store_true")
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()
    result = expanded(args.bounded)
    for key in ["roots","bindings"]:
        print(key, result[key]["counts"])
    if args.out:
        with args.out.open("x", encoding="utf8") as target:
            json.dump(result,target,ensure_ascii=False,separators=(",",":"))
            target.write("\n")
