"""在 lean 下严格比对已独立复核的整版。只读受审摘要，不能在验收时重签。"""
import hashlib, json, re, subprocess, sys
from pathlib import Path

HOME = Path(__file__).resolve().parent
ROOT = HOME.parents[1]
CHECKS = "History Invariant Progress Termination Effective Replay ReviewPrefix ReviewTransfer ReviewFailure Evidence".split()
BIN = ("forward","algebra","algebraSources","algebraBranches")
ALLOWED = {"propext","Classical.choice","Quot.sound"}


def require(ok, why):
    if not ok:
        raise ValueError(why)


def sha(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f,"sha256").hexdigest()


def data(name):
    return json.loads((HOME/name).read_bytes())


def command(folder,*args,raw=None):
    r=subprocess.run(args,cwd=folder,input=raw,capture_output=True,encoding="utf8")
    require(r.returncode==0,str(args)+"\n"+(r.stdout+r.stderr)[-1300:])
    return r.stdout


def source(folder):
    files=[folder/p for p in ("AlgebraMain.lean","AlgebraSources.lean","AlgebraBranches.lean",
                              "CertifiedRules.lean","lean-toolchain","lakefile.toml","lake-manifest.json")]
    for lib in ("Calculus","Finite","Space","Rules"):
        files.extend((folder/lib).rglob("*.lean"))
    return {f.relative_to(folder).as_posix():sha(f) for f in sorted(files)}


def inputs():
    files=[ROOT.parent/"facts/canonical/source-policy.md",ROOT.parent/"facts/text/articles/156717aa7f6b1574.txt",
           ROOT/"audit/isolated.json",ROOT.parent/"verification/math-lock.json"]
    files.extend(ROOT/"audit/joint"/("choice-"+name+".jsonl")
                 for name in ("events","visibility","outside-observations","outside-five"))
    for f,pattern in [("facts/data","*.json"),("docs/math","*.md"),("verification","*.py"),
                      ("lean/tests","*.lean"),("lean/tests","*.py"),("lean/tests","*.json*")]:
        files.extend((ROOT.parent/f).rglob(pattern))
    for ext in ("*.py","*.lean"):
        files.extend(HOME.glob(ext))
    return {f.relative_to(ROOT.parent).as_posix():sha(f) for f in sorted(files)}


def artifacts(folder):
    path=folder/".lake/build/bin"
    a,b=[(path/(name+".exe")).read_bytes() for name in BIN[:2]]
    # LLD 写入 PE 导出名和相应 CodeView 记录。其余每一字节必须相同。
    def normalize(buf,name):
        require(buf.count(name)==1,"导出名")
        i=buf.index(b"LLD PDB.")-8
        require(buf[i-4:i]==b"RSDS","CodeView")
        return (buf[:i]+buf[i+8:]).replace(name,b"program.exe")
    require(normalize(a,b"forward.exe")==normalize(b,b"algebra.exe"),"入口与受审程序不一致")
    return {k:sha(path/(k+".exe")) for k in BIN}


def proofs(folder,logs=None):
    info={}
    axioms={}
    for name in CHECKS:
        text=(logs/("final-"+name+".txt")).read_text("utf-8-sig") if logs else command(
            folder,"lake","env","lean",str(HOME/(name+".lean")))
        require("sorry" not in text and "error:" not in text,name+" 占位或缺证")
        if name=="Evidence":
            for line in text.splitlines():
                if not line.startswith("受审 "):continue
                item=json.loads(line[3:])
                key=item.pop("name")
                require(key not in info and set(item["axioms"])<=ALLOWED,"声明或公理 "+key)
                item["deps"].sort()
                item["axioms"].sort()
                info[key]=item
        else:
            rows=re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",text)
            require(rows,"没有公理输出 "+name)
            for key,items in rows:
                axs=sorted(t.strip() for t in items.split(","))
                require(set(axs)<=ALLOWED,"公理 "+key)
                axioms[key]=axs
    require(len(info)==43 and sum(r["theorem"] for r in info.values())==34,"验收根不全")
    require(set(info["main"]["deps"])=={"Rules.Driver:Rule.Driver.serve","Rules.Round:Rule.Round.program",
        "Rules.Round:Rule.Round.policy","Rules.Round:Rule.Round.extra"},"入口依赖")
    return {"声明":info,"传递公理":axioms}


def observations(bins):
    a=bins["algebra"][:10]
    t=bins["algebraBranches"][:10]
    paths=["paths-"+a+".json","independent-"+a+".json","branches-"+t+".json",
           "timing-"+a+".json","review-"+a+".json","binding-scope.json","witness-scope.json"]
    p,i,b,t,r,g,w=map(data,paths)
    require(p["sha256"]==i["sha256"]==r["sha256"]==t["algebra"]["hash"]==bins["algebra"],"证据程序版本")
    require(b["checker"]==bins["algebraBranches"] and
            p["inputSHA"]==b["input"]==sha(ROOT/"audit/isolated.json"),"输入或改选检查版本")
    require(len(p["cases"])==21 and all(x["issue"] is None and x["views"]==[True]*4 for x in p["cases"])
            and sum(x["steps"] for x in p["cases"])==2065,"路径")
    require(sum(len(x["batches"]) for x in p["cases"])==22 and
            [(j,x["suppressed"]) for j,x in enumerate(p["cases"]) if x["suppressed"]]
            ==[(12,[44,93]),(13,[44,93])],"同批公示差异")
    require(len(i["cases"])==19 and sum(x["steps"] for x in i["cases"])==1824 and
            all("error" not in x and all(0<=x[k]<x["steps"] for k in ("盘面","事件"))
                for x in i["cases"]),"复算或篡改首差")
    paths.append("recalc-"+a+".json")
    extra=data(paths[-1])
    require(extra["sha256"]==bins["algebra"] and len(extra["cases"])==12 and
            len({x["name"] for x in extra["cases"]})==12,"选择及发布时序")
    require(len(b["cases"])==21 and [sum(x[k] for x in b["cases"]) for k in ("branches","extra")]==[2842,7584],"改选")
    require(t["algebra"]["FS"]["count"]==40320 and t["algebra"]["LL"]["cardinality"]==827240261886336764177,"分页")
    require(len({x["cmd"] for x in r["runs"]})>=25 and
            all(x["exit"]==0 and x["source"]==sha(ROOT/x["cmd"].split()[-1])
                for x in r["runs"]),"场景复跑")
    require(g["原键"]==w["原键"]==2477 and not g["未绑定入口"] and r["export"]==w["导出"]==g["导出"],"绑定")
    require(r["witness"]==w["证据摘要"]==sha(HOME/"witness-index.tsv"),"见证表")
    return {f:sha(HOME/f) for f in paths+["negative-legacy.txt","baseline/version.json","baseline/locked.zip",
        "math-review-current.md","binding-review-current.md","proof-adr019.md","recalc.md"]}


def snapshot(folder,logs=None):
    bins=artifacts(folder)
    return {"编译器":command(folder,"lake","env","lean","--version").strip(),
            "程序":bins,"源码":source(folder),"输入":inputs(),"记录":observations(bins),
            **proofs(folder,logs)}


def compare(want,got):
    errors=[]
    for k in want.keys()|got.keys():
        a,b=want.get(k),got.get(k)
        if a==b:continue
        if isinstance(a,dict) and isinstance(b,dict):
            errors.extend(k+"/"+x for x in a.keys()|b.keys() if a.get(x)!=b.get(x))
        else:errors.append(k)
    require(not errors,"拒绝切换 "+", ".join(sorted(errors)[:24]))


def negatives(good):
    def reject(kind,changes):
        try:compare(good,good|changes)
        except ValueError:
            print("已拒绝",kind)
            return
        raise AssertionError(kind)
    defs=good["声明"]
    key="Rule.reachable_progress"
    reject("缺少可推进定理",{"声明":{n:r for n,r in defs.items() if n!=key}})
    for why,field,value in [("缩小量词","type","0"),("同值替身","body","1"),
                            ("占位","axioms",["sorryAx"]),("更换依赖","deps",[])]:
        reject(why,{"声明":defs|{key:defs[key]|{field:value}}})
    for group in ["程序","源码","记录","输入","传递公理"]:
        reject(group+"异版",{group:{}})


def reject_lean_copies(folder):
    src=(HOME/"Progress.lean").read_text("utf-8-sig")
    real="  Rule.reachable_progress\n"
    require(src.count(real)==1,"变异目标")
    weaker="theorem weaker (bad : False) : ∀ c s, raw c s → outcome s = none → ∃ l t, step program s l = .ok t := bad.elim\n"
    narrow=src.replace("example : ∀ c s,",weaker+"example : ∀ c s,",1).replace(real,"  weaker\n")
    missing=src.replace(real,"  missingProof\n")
    for label,copy,expected in (("漏证",missing,"missingProof"),("缩小量化",narrow,"type mismatch")):
        r=subprocess.run(["lake","env","lean","--stdin"],cwd=folder,input=copy,
                         encoding="utf8",capture_output=True)
        require(r.returncode and expected in r.stdout,label+" 副本未被预期拒绝 "+r.stdout[:220])
    alt=(HOME/"Evidence.lean").read_text("utf-8-sig")
    proof="theorem fakeProof : True := by " + "sor" + "ry\n"
    alt=alt.replace("open Lean Elab Command",proof+"open Lean Elab Command").replace("`Rule.reachable_inv,","`fakeProof,")
    r=subprocess.run(["lake","env","lean","--stdin"],cwd=folder,input=alt,encoding="utf8",capture_output=True)
    require(r.returncode and "未许可公理" in r.stdout and "sorryAx" in r.stdout,"占位检查失效 "+r.stdout[:200])
    print("Lean 接口已拒绝漏证、缩小量化和占位三份独立副本",flush=True)


def strict(folder):
    want=data("release.json")
    command(folder,"lake","build")
    # Boundary 的审阅依赖还包括正式运行入口不需要的模块，干净构建须显式生成。
    imports=re.findall(r"^import ((?:Calculus|Space)\.\w+)$",
                       (HOME/"Boundary.lean").read_text("utf-8-sig"),re.M)
    require(len(imports)==10,"内核审阅入口缺失")
    command(ROOT,"lake","build",*imports)
    reject_lean_copies(folder)
    for tool in ("baseline_check","boundary","sources","bindings","witnesses"):
        print(command(ROOT,sys.executable,"-B","-X","utf8",str(HOME/(tool+".py"))).strip().splitlines()[-1],flush=True)
    got=snapshot(folder)
    if folder!=ROOT:
        src=source(ROOT)
        compare({"候选源":got["源码"]},{"候选源":src|{"lakefile.toml":got["源码"]["lakefile.toml"]}})
        for exe in BIN[1:]:
            require(sha(ROOT/".lake/build/bin"/(exe+".exe"))==got["程序"][exe],"工作区与隔离产物 "+exe)
    compare(want,got)
    negatives(got)
    print("严格验收通过",len(got["声明"]),"个声明根",len(got["传递公理"]),"项公理核验",got["程序"]["forward"])


if __name__=="__main__":
    import argparse
    parser=argparse.ArgumentParser()
    parser.add_argument("--strict",action="store_true",required=True)
    parser.add_argument("--staged",type=Path)
    args=parser.parse_args()
    strict(args.staged.resolve() if args.staged else ROOT)

