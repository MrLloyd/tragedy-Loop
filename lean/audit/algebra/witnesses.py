"""把实证和定理追加为独立的证据列，不从声明命中推断行为，也不修改历史分类。"""
import csv
import io
import json
from pathlib import Path
from collections import Counter
from functools import lru_cache
import re
import sys

import witness_flow
import witness_friendly
import witness_modules
from sources import home, digest, locked, require


@lru_cache(None)
def anchor(name):
    location,tag = name.split("#")
    file = Path(location)
    require(file.is_file() and file.resolve().is_relative_to(Path.cwd()),"缺证据文件 "+name)
    content = file.read_text("utf-8-sig")
    # 此处只解决定位和版本问题，见证的预期及其断言由测试本身执行。
    if tag == "Domain.power":
        match = re.search(r"example .*Domain\.power",content)
    elif tag == "clauses":
        match = re.search(r"^clauses\s*=",content,re.M)
    else:
        match = re.search(r"(?:def|theorem|lemma|abbrev|structure|inductive|class)\s+"+re.escape(tag)+r"(?!\w)",content)
    require(match is not None,"证据入口不存在 "+name)
    return content.count("\n",0,match.start())+1,digest(content.replace("\r\n","\n").encode())


def build(record):
    req,old = locked()
    rows = {}
    with (home/"constant-paths.tsv").open(encoding="utf8",newline="") as inp:
        for row in list(csv.reader(inp,delimiter="\t"))[1:]:
            require(row[0] not in rows,"重复常量 "+row[0])
            rows[row[0]] = "静态核验","audit/algebra/source_values.py#source_map audit/algebra/bindings.py#check_static",row[4]+"，"+row[5]
    for group in [witness_flow,witness_friendly,witness_modules]:
        group_rows = group.witnesses(req)
        require(rows.keys().isdisjoint(group_rows),"重复范围 "+str(set(rows)&set(group_rows)))
        rows.update(group_rows)
    require(set(req)==set(rows),"证据差集 "+str(set(req)^set(rows)))
    binding = home/"binding-index.tsv"
    bound = json.loads((home/"binding-scope.json").read_bytes())
    require(bound["索引摘要"] == digest(binding.read_bytes()),"绑定版本漂移")
    require(bound["导出"] == json.loads((home/"expression-graph.json").read_bytes())["export"],"程序版本漂移")
    stream = io.StringIO(newline="")
    writer = csv.writer(stream,delimiter="\t",lineterminator="\n")
    writer.writerow(["原键","勘误后","证据类型","实际运行或证明入口","入口行","见证范围"])
    kinds,previous,branches = Counter(),Counter(),Counter()
    versions = {}
    for k in req:
        kind,sites,note = rows[k]
        require(kind in {"静态核验","局部代入","合法历史","定理","构造"} and sites and note,"证据字段 "+k)
        tags = list(dict.fromkeys(sites.split()))
        lines = []
        for path in tags:
            n,sha = anchor(path)
            versions[path.split("#")[0]] = sha
            lines.append(str(n))
        state = old[k][2]
        writer.writerow([k,state,kind," ".join(tags)," ".join(lines),note])
        kinds[kind]+=1
        if state != "已登记":
            previous[kind]+=1
        if state == "分支待核":
            branches[kind]+=1
    require(sum(previous.values()) == 741 and sum(branches.values()) == 666,"旧分类差集")
    out = stream.getvalue().encode()
    report = {"导出":bound["导出"],"原键":len(rows),"全体":dict(kinds),"勘误后待核":dict(previous),
              "其中分支待核":dict(branches),"证据摘要":digest(out),"入口文件摘要":versions}
    index,scope = home/"witness-index.tsv",home/"witness-scope.json"
    if record:
        index.write_bytes(out)
        scope.write_bytes((json.dumps(report,ensure_ascii=False,sort_keys=True,indent=2)+"\n").encode())
    require(index.read_bytes()==out and json.loads(scope.read_bytes())==report,"见证索引或文件摘要漂移")
    print("覆盖",len(rows),"条，",len(versions),"个证据文件，",anchor.cache_info().currsize,"个入口")
    print("全体",dict(kinds),"旧待核",dict(previous),"旧分支",dict(branches))


if __name__ == "__main__":
    build("--record" in sys.argv)

