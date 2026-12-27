"""按受审文件、Lean 真实声明与依赖共同核验纯值内核，不加载具体规则。"""
from pathlib import Path
from hashlib import sha256
import json, subprocess, sys

home = Path("audit/algebra")
lock = home / "kernel-v5.json"
allow = {"Classical.choice","propext","Quot.sound"}
roots = ["Calculus.Verify","Space.CostExpand","Space.Exchange","Space.Completion","Space.Binding","Space.CostBound","Space.SafetyExact","Calculus.Policy","Calculus.Book","Calculus.Collections"]

def sources():
    todo, found = roots.copy(), {}
    while todo:
        mod=todo.pop()
        if mod in found or mod.startswith(("Lean.","Std.","Init.")) or mod in {"Std","Init"}:
            continue
        if not mod.startswith(("Calculus.","Space.")):
            raise ValueError("内核越界 "+mod)
        s=Path(mod.replace(".","/")+".lean").read_text("utf8")
        found[mod]=s
        for line in s.splitlines():
            if line.startswith("import "):
                todo.extend(line.split()[1:])
    return found

def digest(s):
    return sha256(s.encode("utf8")).hexdigest()

def validate(actual, baseline):
    for name in sorted(set(actual) | set(baseline)):
        if actual.get(name) != baseline.get(name):
            raise ValueError("受审定义漂移 "+name)

def lean(*args, source=None):
    return subprocess.run(["lake","env","lean",*args],input=source,
        text=True,encoding="utf8",stdout=subprocess.PIPE,stderr=subprocess.STDOUT,check=True).stdout

def scan(ss):
    seen, row = set(), []
    for line in lean("audit/algebra/Boundary.lean").splitlines():
        d = json.loads(line)
        seen.add(d["module"])
        if set(d["axioms"])-allow:
            raise ValueError("未许可公理 "+d["name"])
        for e in d["deps"]:
            if e.split(":")[0] not in ss:
                raise ValueError("越界依赖 "+d["name"]+" → "+e)
        d["deps"].sort()
        row.append(json.dumps(d,sort_keys=True))
    if seen!=set(ss):
        raise ValueError("导入闭包不同 "+str(seen ^ set(ss)))
    print("受审内核",len(ss),"模块，Lean 声明",len(row))
    return {"文件":{k:digest(v) for k,v in ss.items()},"声明":digest("\n".join(sorted(row)))}

def negatives(ss, baseline):
    mod="Calculus.Eval"
    original=ss[mod]
    pattern="need (\"缺字段 \" ++ f) (s.now.lookup f)"
    mutants = [
        ("按编号查位置",original.replace(pattern,'if s.now.lookup "事件号" == some (.n 17) then .ok (.n 0) else '+pattern)),
        ("字符串指令",original.replace(pattern,'if f == "覆盖" then .ok (.n 0) else '+pattern)),
        ("专用生成",original+"\n"+"\n".join("def dispatch"+str(i)+" : Rule.V := .n "+str(i) for i in range(7))),
        ("同值回调",original.replace("def readAt", "def hook (g : Unit → Result V) := g ()\ndef readAt").replace(pattern,'hook (fun _ => '+pattern+')'))]
    for kind, s in mutants:
        if s==original:
            raise AssertionError("注入未生效")
        lean("--stdin",source=s)
        try:
            validate({k:digest(v) for k,v in (ss|{mod:s}).items()},baseline["文件"])
        except ValueError as err:
            print("可编译副本已拒绝",kind,err)
        else:
            raise AssertionError(kind)

if __name__=="__main__":
    ss=sources()
    actual=scan(ss)
    if "--record" in sys.argv:
        lock.write_text(json.dumps(actual,ensure_ascii=False,sort_keys=True,indent=2)+"\n","utf8")
    base=json.loads(lock.read_bytes())
    validate(actual["文件"],base["文件"])
    validate(actual,base)
    negatives(ss,base)
