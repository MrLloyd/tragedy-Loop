"""在独立临时树复核分桶候选。只读旧验收模块。"""
import json, os, shutil, subprocess as sp, sys, tempfile, types
from pathlib import Path

HERE = Path(__file__).resolve().parent
R = HERE.parent
L = R.parents[2]
sys.path[:0] = [str(R/"edge-cost"), str(R/"edge-review")]
import audit as old
import bench
import hooks
from audit import sha, check
import check as review

NEW = "8edf66f5b7131a7595deb9fecb9d89b143eb376ecbfaf76179f8aafde56997f7"
STEP = "7755cbed831d9ca60fa23eff61f379bec306e56b3c2d4fee325396c9d9b430b1"
dirs = ("Protagonist","Calculus","Finite","Space","Rules")

def sources(root):
    lock = json.loads((R/"lock.json").read_bytes()) | bench.CHANGES
    lock["Protagonist/StepReuse.lean"] = STEP
    actual = {p.relative_to(root).as_posix():sha(p.read_bytes())
              for d in dirs for p in (root/d).rglob("*.lean")}
    actual.update({p:sha(((L if p.startswith("audit/") else root)/p).read_bytes()) for p in lock if not p.endswith(".lean")})
    check(actual == lock, "源码集合或摘要变化")

def order_test():
    src = (R/"BucketCheck.lean").read_text(encoding="utf8")
    marker = "  let tree := V.pair"
    check(src.count(marker)==1,"反例位置变化")
    extra = """
  -- 同一空值摘要 5，调换元素仍同桶，必须保留两个不同执行键。
  let ab := [V.null .nat, V.null .bit]
  collision t (mk (.many .seq .nat ab)) (mk (.many .seq .nat ab.reverse))
  let ns := [V.n 1, V.n 2]
  requireOk (hash (mk (.many .seq .nat ns)) !=
    hash (mk (.many .seq .nat ns.reverse))) "元素有序折叠"
  IO.println "元素交换同桶与有序折叠通过"
"""
    review.proof(["--stdin"],src.replace(marker,extra+marker).encode())

def receipts():
    shutil.copyfile(HERE/"Receipts.lean","Receipts.lean")
    review.proof(["-c","Receipts.c","Receipts.lean"])
    old.run("leanc","-O2","-o","Receipts.exe","Receipts.c","@tickets.rsp")
    for qs,ref in zip(old.controls(),old.reference(),strict=True):
        out = sp.check_output([Path("Receipts.exe").resolve()],input=b"".join(qs),timeout=300)
        check(out=="".join(ref["lines"]).encode(),"回执进程响应")
    print("16 行全键、完整地址、旧票后缀与依赖答案通过")

def proofs():
    receipts()
    order_test()
    review.inspect_c()
    review.protocol()
    for name in "BucketCheck Reindex StepCheck TraversalCheck IntakeCheck GrantCheck".split():
        review.proof([review.tests/(name+".lean")])
    for name in ["EdgeReview","SessionCheck"]:
        review.proof(["-c",name+".c",review.tests/(name+".lean")])
        old.run("leanc","-O2","-o",name+".exe",name+".c","@tickets.rsp")
        for line in review.run(Path(name+".exe").resolve()).splitlines():
            if not line.startswith("PF="):
                print(line)

def enter(folder):
    os.chdir(folder)
    os.environ["TMP"] = os.environ["TEMP"] = str(Path.cwd())

def setup():
    for d in dirs:
        for f in (L/d).rglob("*.lean"):
            dst = f.relative_to(L)
            dst.parent.mkdir(parents=True,exist_ok=True)
            shutil.copyfile(f,dst)
    for f in ["protagonist.toml","lake-manifest.json","lean-toolchain",
              "audit/joint/example.jsonl", *["audit/joint/reuse/"+n+".lean" for n in
              "BucketCheck Reindex StepCheck TraversalCheck IntakeCheck GrantCheck EdgeReview SessionCheck".split()]]:
        Path(f).parent.mkdir(parents=True,exist_ok=True)
        shutil.copyfile(L/f,f)
    shutil.copytree(L/"audit/joint/fixtures","audit/joint/fixtures")
    sources(Path("."))


def instrument(name, src):
    if name != "StepReuse":
        return hooks.instrument(name,src)
    check("reprLabel" not in src and "lean_format_pretty" not in src, "意外标签打印")
    check("logBucket" in src and "valuesBucket" in src, "定位点变化")
    # 新生成布局没有两个格式化探针，其他探针仍严格匹配次数。
    code = (old.HERE/"hooks.py").read_text(encoding="utf8")
    check(sha((old.HERE/"hooks.py").read_bytes()) ==
          "972112adae49b105d3381e042a2a3f01a878a5d7a8678874bcb7b36eb56bbd0c","旧探针摘要")
    lines = [x for x in code.splitlines() if "reprLabel" not in x and "lean_format_pretty" not in x]
    check(len(lines)==len(code.splitlines())-2,"探针布局")
    ns = {}
    exec("\n".join(lines),ns)
    return ns["instrument"](name,src)

def measure():
    check(sha(old.exe.read_bytes())==NEW,"候选摘要")
    old.instrument = instrument
    old.link()
    old.link_tickets()
    r = dict(candidate=NEW, instruments={n:sha(Path(n).read_bytes()) for n in ("count.exe","tickets.exe")},
             lean=sp.check_output(["lean","--version"]).decode().strip(),python=sys.version.split()[0])
    for k,p in [("plain",old.exe),("meter","count.exe")]:
        print(k)
        r[k] = [old.sample(p,i) for i in range(2)]
    print("回执、堆和原森林")
    traces = [old.tickets(i) for i in range(2)]
    r["audit"] = [old.summarize(t,m) for t,m in zip(traces,r["meter"],strict=True)]
    r["traceSHA256"] = [sha("\n".join(t).encode()) for t in traces]
    return r
def structural(obj):
    if isinstance(obj,list):
        return list(map(structural,obj))
    if isinstance(obj,dict):
        return {k:structural(v) for k,v in obj.items() if not k.endswith("Ms")
                and k not in ("ns","peak","pretty","getEq","putEq")}
    return obj

def verify(r):
    data = (old.HERE/"evidence.json").read_bytes()
    check(sha(data.replace(b"\r\n",b"\n"))=="8478ab2bee2da6eff27e1ed3a6d21075647acfec51ec9158f61289737c9a3a89","旧证据")
    ref = json.loads(data)
    old.verify(ref)
    repeat = (old.HERE/"repeat.json").read_bytes()
    check(sha(repeat)=="e4c1504043308d6d3b41d2cf8bf9fe239ee3e5ed1ced6fdc200df90f35f489f5","复测摘要")
    rep = json.loads(repeat)
    for k in ("plain","meter","heap","forest"):
        base = ref[k][1][-1] if k in ("plain","meter") else ref["audit"][1][k]
        check(structural(rep[k])==structural(base),"旧复测 "+k)
    for op in ("norm","exec"):
        for field in ("getEq","putEq","pretty"):
            check(rep["meter"][op][field]==ref["meter"][1][-1][op][field],"旧比较")
    # 在独立命名空间用新锁调用同一整套断言，原模块仍校验旧锁。
    types.FunctionType(old.verify.__code__,dict(vars(old),NEW=NEW))(r)
    for k in ("plain","meter"):
        check(structural(r[k])==structural(ref[k]),"工作量变化 "+k)
    for before,now in zip(ref["audit"],r["audit"],strict=True):
        check(before["pages"]==now["pages"],"回执、来源或队位变化")
        for op in ("norm","exec"):
            for k in ("depth","point"):
                check(before["bins"][op][k]==now["bins"][op][k],"同深组变化")
        if "forest" in before:
            check(structural(before["forest"])==structural(now["forest"]),"森林变化")
    for group in r["meter"]:
        print([{k:sum(row[op].get(k,0) for row in group)
                for k in ("requests","calls","getEq","putEq")} for op in ("norm","exec")])
    print(r["audit"][1]["bins"])

def main():
    sources(L)
    data = (HERE/"evidence.json").read_bytes().replace(b"\r\n",b"\n")
    check(sha(data)=="be3d21aca2d7e2738ba2a7d7612b03571c799e2d69f1f9871faada590d745cb6","新记录摘要")
    frozen = json.loads(data)
    verify(frozen)
    check(frozen["audit"][1]["heap"]==json.loads((old.HERE/"repeat.json").read_bytes())["heap"],"堆图变化")
    if sys.argv[1:]==["--run"]:
        with tempfile.TemporaryDirectory(dir=L/".lake",prefix="cost-") as tmp:
            try:
                enter(tmp)
                setup()
                old.run("lake","-f","protagonist.toml","build","protagonist")
                r = measure()
                verify(r)
                for k in ("audit","meter"):
                    check(structural(frozen[k])==structural(r[k]),"复现 "+k)
                for x,y in zip(frozen["meter"],r["meter"],strict=True):
                    for a,b in zip(x,y,strict=True):
                        for op in ("norm","exec"):
                            for field in ("getEq","putEq"):
                                check(a[op].get(field)==b[op].get(field),"判等变化")
                proofs()
                print(json.dumps(r,ensure_ascii=False))
            finally:
                os.chdir(L)
    else:
        check(len(sys.argv)==1,"仅支持 --run")

if __name__=="__main__":
    main()
