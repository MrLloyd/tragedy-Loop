"""核对 Lean 内核声明、直接引用与受审版本。在 lean/ 运行。"""
from pathlib import Path
import hashlib
import json
import re
import subprocess
import sys
from baseline import verify
from specializations import verify_instances
from branches import verify_branches

BASE=Path("audit")
LOCK=BASE/"review.json"
EXE=Path(".lake/build/bin/forward.exe")


def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def command(*args, data=None):
    p=subprocess.run(args,input=data,capture_output=True,encoding="utf8")
    require(not p.returncode, p.stderr+p.stdout[:1000])
    return p.stdout.strip()


def read_bindings(text):
    forward, reverse={},{}
    for row in text.splitlines():
        key, name, caller, proof=row.split("\t")
        require(key not in forward,"重复键 "+key)
        require(name not in reverse,"重复声明 "+name)
        forward[key]=(name,caller,proof)
        reverse[name]=key
    return forward,reverse


def check(ds,bindings,expected):
    unknown=[]
    for name,d in ds.items():
        bad=set(d["axioms"])-{"propext","Quot.sound","Classical.choice"}
        require(not bad,f"{name} 公理 {bad}")
    reached=set()
    queue=["main"]
    while queue:
        name=queue.pop()
        if name in reached or name not in ds:
            continue
        reached.add(name)
        queue.extend(ds[name]["deps"])
    require("handle" in ds["main"]["deps"],"main 分派")
    for k,(name,caller,proof) in bindings.items():
        require(k in expected, "未知键 "+k)
        require(name in reached and caller in reached and name in ds[caller]["deps"],
                f"{k} 入口 {caller} 未调用 {name}")
        if proof!="-":
            require(ds[proof]["theorem"],proof)
            target="Forward.solitary" if name.endswith(("I6","I8","I9")) else name
            require(target in ds[proof]["type"],f"{proof} 未约束 {target}")
            if target!=name:
                require(target in ds[name]["deps"],f"{k} 共式错绑")
    for n in ds:
        if n.startswith("Forward.") and n.count(".")==1 and not ds[n]["theorem"]:
            if n.split(".")[1].startswith(("inst","repr","decEq","beq","toJson","fromJson")):
                continue
            if n not in {x[0] for x in bindings.values()} and n not in AUX: unknown.append(n)
    require(not unknown,"未登记声明 "+str(unknown))
    projections={}
    used=set()
    for r in (BASE/"projections.tsv").read_text("utf8").splitlines():
        key,obj,selector=r.split("\t")
        endpoint=(obj,selector)
        require(key in expected and key not in bindings and key not in projections,"字段键 "+key)
        require(endpoint not in used,"重复投影 "+key)
        require(bindings[key.split("/")[0]][0]==obj and obj in reached,"字段对象 "+key)
        require(selector in reached and selector.rsplit(".",1)[0] in ds[obj]["type"],"投影类型 "+key)
        projections[key]=endpoint
        used.add(endpoint)
    instances=verify_instances(BASE,bindings,reached)
    pending=expected-bindings.keys()-projections.keys()-instances.keys()
    return projections,instances,verify_branches(BASE,ds,reached,pending)


AUX={"Forward."+k for k in "TokenSafe Bag Change Fault Hero Inv Key Panel Seats Source Visible actionKey add ai allSeats allSubsets alonePart appraise autoRank bagEq boards clearBoard combinations crowd panelDelta differences disclose enabled endingInstruction expand fails finish gain guesses heroes meterAfter immediate sliceBy digitWord incidentJob injections job kill letterSeat loss modules multiplicity nearAt openingMenu options orders resolve reveal reviving roleAt seats segmentPair setEq stackWeight sub userLabels xTitle zipParts zombieTargets".split()}

def review(ds,bindings):
    files=[*Path("Model").rglob("*.lean"),*Path("Proof").rglob("*.lean"),
           *Path(".").glob("*.lean"),Path("lean-toolchain"),Path("lakefile.toml"),
           Path("lake-manifest.json"),BASE/"Export.lean",BASE/"Acceptance.lean",BASE/"branches.tsv",BASE/"requirements.tsv",BASE/"projections.tsv",BASE/"instances.tsv"]
    result={"文件/"+p.as_posix():digest(p) for p in files}
    for k,(n,c,t) in bindings.items():
        result["绑定/"+k]=[n,c,t]
    reviewed={"main","handle",*AUX.intersection(ds),*[s for v in bindings.values() for s in v if s!="-"]}
    reviewed.update(n for n,d in ds.items() if d["theorem"] and d["module"].startswith("Proof.") and n.startswith("Forward.") and n.count(".")==1)
    for n in sorted(reviewed):
        result["声明/"+n]=ds[n]
    result["程序SHA256"]=digest(EXE)
    result["Lean"]=command("lean","--version")
    result["Lake"]=command("lake","--version")
    return result


def compare(ref,actual):
    diff=[k for k in sorted(ref.keys()|actual.keys()) if ref.get(k)!=actual.get(k)]
    require(not diff,"受审版本差异 "+" ".join(diff))


def witness():
    requests=[]
    results=[]
    for m,key in [("FS","FS.I6"),("BTX","BTX.I8"),("BTX+","BTX+.I9")]:
        for a,b in [("医生","职员"),("职员","医生")]:
            for size in (0,1,2):
                board=[[a,"医院"],[b,"医院"],["妹妹","医院"]][:size+1]
                requests.append(dict(op="solitude",scope=m,holder=a,living=board))
                results.append({"ok":[m,key,a,b] if size==1 else None})
    raw=command(str(EXE),data="".join(json.dumps(v,ensure_ascii=False)+"\n" for v in requests))
    require([json.loads(line) for line in raw.splitlines()]==results,"独处实参")
    print("三作用域、两持有者、三种邻居数，18 项通过")


def main():
    verify()
    bindings,reverse=read_bindings((BASE/"bindings.tsv").read_text("utf8"))
    expected={r.split("\t")[0] for r in (BASE/"requirements.tsv").read_text("utf8").splitlines()
              if r.split("\t")[1] in {"计算","引用","常量","常量字段"}}
    ds={d["name"]:d for d in map(json.loads,command("lake","env","lean","audit/Export.lean").splitlines())}
    projections,instances,branches=check(ds,bindings,expected)
    gaps=command("lake","env","lean","audit/Acceptance.lean").splitlines()
    for g in gaps:
        print(g)
    record=review(ds,bindings)
    for k,(obj,field) in projections.items():
        reverse[field+"("+obj+")"]=k
        record["字段/"+k]=[obj,field]
    for k,(obj,field,call) in instances.items():
        reverse[obj+"/"+field]=k
        record["实例/"+k]=[obj,field,call]
    for k,(selector,evidence) in branches.items():
        require(selector not in reverse,"反查冲突 "+selector)
        reverse[selector]=k
        record["分支/"+k]=[selector,evidence]
    if "--record" in sys.argv:
        LOCK.write_text(json.dumps(record,ensure_ascii=False,indent=2)+"\n","utf8")
    compare(json.loads(LOCK.read_text("utf8")),record)
    witness()
    print("程序 SHA256",digest(EXE))
    missing=sorted(expected-bindings.keys()-projections.keys()-instances.keys()-branches.keys())
    print("登记",len(bindings),"另有字段",len(projections),"静态特化",len(instances),"分支",len(branches),"未接入或待细核",len(missing))
    if "--pending" in sys.argv:
        print("\n".join(missing))
    if "--strict" in sys.argv:
        require(not missing and not gaps, f"未接入项 {len(missing)}，全称定理缺口 {len(gaps)}")
    for arg in sys.argv[1:]:
        if arg.startswith("--"): continue
        k=reverse.get(arg,arg)
        print(k,bindings.get(k,projections.get(k,instances.get(k,branches.get(k,"未接入")))))


if __name__=="__main__":
    main()
