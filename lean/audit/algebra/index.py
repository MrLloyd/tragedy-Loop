"""从独立来源及 Lean 实际导出构造双向索引。必须从 lean 目录运行。"""
from copy import deepcopy
from pathlib import Path
import json
import subprocess
import sys
import zipfile

here = Path(__file__).resolve().parent
with zipfile.ZipFile(here/"baseline/locked.zip") as z:
    source = z.read("lean/audit/requirements.tsv").decode("utf-8-sig")
sources = {r[0]: r[1:] for r in (line.split("\t") for line in source.splitlines())}
# 对照 G12.1、模组式与来源 independently 固定。执行端不读取本表。
direct = {"FS.I6": "G12.独处", "BTX.I8": "FS.I6", "BTX+.I9": "BTX.I8"}

def require(ok, k):
    if not ok:
        raise ValueError(k)

def nodes(x, path="body"):
    if not isinstance(x, dict):
        return
    if len(x) == 1 and next(iter(x)) in {"lit","var","field","un","bin","cond","bind","fold","call"}:
        yield path, next(iter(x))
        if "lit" in x:
            return
    for k, v in x.items():
        yield from nodes(v, path+"."+k)

def audit(data, src):
    formulas = data["book"]["library"]
    lookup = {f["key"]: f for f in formulas}
    require(len(lookup) == len(formulas), "重复键")
    expected = {k+"/能力1" for k in direct}
    require(set(lookup) == expected | set(direct) | {"G12.独处","G2.N⁻"}, "表达差集")
    forward, reverse = {}, {}
    for name in sorted(expected):
        root = lookup[name]
        k = name.split("/")[0]
        require(name in src and src[name][0]=="计算", "来源或分类 "+name)
        scope = k.split(".")[0]
        call = root["body"]["call"]
        args = call["arg"]["bin"]
        pair = args["x"]["bin"]
        require(call["key"] == k and args["op"] == pair["op"] == "pair"
                and args["y"] == {"var":{"name":root["arg"]}}
                and pair["x"]["lit"]["v"]["key"] == {"sort":"模组","value":scope}
                and pair["y"]["lit"]["v"]["key"] == {"sort":"来源","value":k}, "错绑 "+name)
        chain = [name]
        while k in direct:
            chain.append(k)
            d = lookup[k]
            require(d["body"] == {"call":{"key":direct[k],"arg":{"var":{"name":d["arg"]}}}}, "引式 "+k)
            if direct[k] in direct:
                item = src[k+"/引式"]
                require(item[0] == "引用" and item[3] == direct[k], "引用分类 "+k)
            k = direct[k]
        chain.extend([k,"G2.N⁻"])
        paths = []
        for addr in chain:
            for pos, op in nodes(lookup[addr]["body"]):
                loc = "/".join((name,addr,pos))
                require(loc not in reverse, "节点重复 "+loc)
                origin = addr+"/引式" if addr in direct and direct[addr] in direct else name
                reverse[loc] = [origin,op]
                paths.append(loc)
        forward[name] = {"引用链":chain,"来源":src[name][1],"绑定": [scope,name.split("/")[0],"持有者","活卡冻结盘"],
                         "节点":paths,"证明":["Rule.audit_sound","Rule.read_frame"],"受众":[]}
    for a,b in direct.items():
        if b in direct:
            k=a+"/引式"
            forward[k]={"来源":src[k][1],"节点":[p for p,v in reverse.items() if v[0]==k],"目标":b}
    require({v[0] for v in reverse.values()} == set(forward), "双向差集")
    seen=set()
    for case in data["cases"]:
        arg = case["input"]["pair"]
        holder = arg["x"]["key"]["value"]
        key = case["key"]
        n = len(arg["y"]["many"]["xs"])-2
        edges = case["out"]["many"]["xs"]
        require(len(edges) == int(n == 1), key+" 数量")
        if edges:
            r = edges[0]["pair"]
            actual = [r[u]["pair"][v]["key"]["value"] for u in "xy" for v in "xy"]
            require(actual == [key.split(".")[0],key.split("/")[0],holder,"医生"], "错误来源或目标 "+key)
        seen.add((key,holder,n))
    require(len(data["cases"])==18 and seen == {(k,h,n) for k in expected for h in ("男学生","女学生") for n in range(3)}, "见证差集")
    return {"来源到节点":forward,"节点到来源":reverse,"实际求值":data}

if __name__ == "__main__":
    data=json.loads(subprocess.check_output(["lake","env","lean","--run","tests/Neighborhood.lean"]))
    index=audit(data,sources)
    dest=here/"neighborhood.json"
    if "--record" in sys.argv:
        dest.write_text(json.dumps(index,ensure_ascii=False,indent=1,sort_keys=True)+"\n","utf8")
    require(json.loads(dest.read_bytes())==index, "与受审导出不符")
    for test in range(5):
        d, s = deepcopy(data), deepcopy(sources)
        lib = d["book"]["library"]
        if test==0: lib[0]["body"],lib[1]["body"]=lib[1]["body"],lib[0]["body"]
        if test==1: lib.append(lib[0])
        if test==2: del s["BTX.I8/能力1"]
        if test==3: s["FS.I6/能力1"][0]="说明"
        if test==4: lib[3]["body"]["call"]["key"]="FS.I6"
        try:
            audit(d,s)
        except ValueError as err:
            print("已拒绝",err)
        else:
            raise AssertionError(test)
    print("独处 3×2×3，来源数",len(index["来源到节点"]),"调用节点数",len(index["节点到来源"]))
