"""实装语法树导出、原始来源集合、可定位的节点及实参索引。在 lean 下运行。"""
from pathlib import Path
import csv,sys,json,subprocess,zipfile,hashlib
from collections import Counter, defaultdict

home=Path("audit/algebra")
def digest(x):
    return hashlib.sha256(x if isinstance(x,bytes) else json.dumps(x,ensure_ascii=False,separators=(",",":"),sort_keys=True).encode()).hexdigest()
def require(ok,key):
    if not ok:raise ValueError(key)
def unique(rows,what):
    out={}
    for name,*row in rows:
        require(name not in out,"重复 "+what+name)
        out[name]=row
    return out
def locked():
    with zipfile.ZipFile(home/"baseline/locked.zip") as z:
        raw=z.read("lean/audit/requirements.tsv")
    requirements=unique((x.split("\t") for x in raw.decode("utf-8-sig").splitlines()),"原键")
    old=unique((x.split("\t") for x in (home/"baseline/ledger.tsv").read_text("utf8").splitlines()[1:]),"交接")
    keys={k for k,r in requirements.items() if r[0] in {"常量","常量字段","计算","引用"}}
    require(keys==set(old) and len(keys)==2477,"原始来源集合漂移")
    require(all(requirements[k][0]==r[0] for k,r in old.items()),"交接分类")
    return {k:requirements[k] for k in old},old

def export():
    exe=Path(".lake/build/bin/algebraSources.exe").resolve()
    with subprocess.Popen([exe],stdout=subprocess.PIPE) as p:
        rows=defaultdict(list)
        sha=hashlib.sha256()
        for raw in p.stdout:
            sha.update(raw)
            tag,x=json.loads(raw)
            rows[tag].append(x)
        require(p.wait()==0,"导出失败")
    require(rows["size"]==[[len(rows["formula"]),len(rows["node"])]],"导出截断")
    return rows,sha.hexdigest()

tags=set("lit var field un bin cond bind fold call".split())
def walk(x,path=""):
    if isinstance(x,list):
        for i,v in enumerate(x):yield from walk(v,path+"/"+str(i))
    elif isinstance(x,dict):
        if len(x)==1:
            kind=next(iter(x))
            if kind in tags:
                v=x[kind]
                yield path,kind,v
                if kind=="lit":return
        for k,v in x.items():yield from walk(v,path+"/"+k)
def resolve(obj,path):
    if not path:return obj
    for x in path.split("/")[1:]:obj=obj[int(x)] if isinstance(obj,list) else obj[x]
    return obj

def inspect(data):
    library={x["key"]:x for x in data["formula"]}
    require(len(library)==len(data["formula"]),"公式键重复")
    components=[("式/"+k,x) for k,x in library.items()]
    components+=[(f"节点/{n['point']}/{i}/{n['key']}",n) for i,n in enumerate(data["node"])]
    components+=[("发布",data["publish"][0]),("有效",data["policy"][0])]
    graph={}
    refs=defaultdict(list)
    for name,obj in components:
        ops=Counter()
        reads=set()
        calls=[]
        for path,k,v in walk(obj):
            ops[k]+=1
            if k=="field":reads.add((v["view"],v["name"]))
            if k=="call":
                target=v["key"]
                require(target in library,"引用无定义 "+target)
                require(resolve(obj,path+"/call/arg")==v["arg"],"实参错位")
                calls.append([path,target,digest(v["arg"])])
                refs[target].append([name,path])
        item=dict(digest=digest(obj),ops=dict(ops),reads=sorted(reads),calls=calls)
        if name.startswith("式/"):item.update(arg=obj["arg"],input=obj["input"],output=obj["output"])
        if name.startswith("节点/"):
            item.update(write={k:[f for f,x in obj["effect"][k]] for k in ("pre","patch")})
        graph[name]=item
    return graph,refs

def main():
    req,old=locked()
    data,sha=export()
    graph,reverse=inspect(data)
    report=dict(export=sha,sourceCount=len(req),legacyPending=sum(r[3]=="gaps" for r in old.values()),
        size=data["size"][0],graph=graph,reverse=reverse)
    print(sha,report["size"],"语法节点",sum(sum(n["ops"].values()) for n in graph.values()),
        "引用边",sum(map(len,reverse.values())),flush=True)
    if "--record" in sys.argv:
        (home/"expression-graph.json").write_text(json.dumps(report,sort_keys=True,ensure_ascii=False,separators=(",",":"))+"\n","utf8")
    if "--root" in sys.argv:
        key=sys.argv[sys.argv.index("--root")+1]
        print(json.dumps(next(f for f in data["formula"] if f["key"]==key),ensure_ascii=False))

if __name__=="__main__":main()
