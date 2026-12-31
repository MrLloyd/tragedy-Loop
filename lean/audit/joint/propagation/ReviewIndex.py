"""独立重建目录、逐键分表、绑定、当前表达和执行差集。缺实参证据不算覆盖。"""
import argparse
import csv
from collections import Counter, defaultdict
import hashlib
from functools import cache
import json
from pathlib import Path
import re
from ReviewFault import HERE,ROOT,EXE,sha,require

INV = ROOT.parent/"docs/inverse"
FACTS = ROOT.parent/"facts"
MATH = ROOT.parent/"docs/math/coverage"
ALG = ROOT/"audit/algebra"
MODULES = set("FS BTX BTX+ MZ MC HSA WM AHR LL".split())
RIE = set("rules identities incidents".split())
SUBJECTS = RIE | {"characters","actions","faq"}
LINK = re.compile(r"facts/data/([a-z]+)/([0-9a-f]{16})\.json")


def table(f):
    with f.open(encoding="utf8") as h:
        yield from csv.DictReader(h,delimiter="\t")


def unique(rows):
    result = {}
    for k,v in rows:
        require(k not in result, ("重复",k))
        result[k] = v
    return result


def diff(x,y,where):
    x,y = set(x),set(y)
    require(x==y,(where,sorted(x-y)[:20],sorted(y-x)[:20]))


def md(f):
    for n,row in enumerate(f.read_text(encoding="utf8").splitlines(),1):
        if row.startswith("|") and row.endswith("|"):
            yield n,row[1:-1].split("|")


def collect():
    modules = unique((r[0],r[1]) for _,r in md(MATH/"catalog.md") if r[0] in MODULES)
    diff(modules,MODULES,"配置")
    catalog = json.loads((FACTS/"data/catalog.json").read_bytes())
    facts = unique((i["id"],i) for i in catalog["items"] if i["kind"] in SUBJECTS and
                   (i["kind"] not in RIE or i["scope"] in modules.values()))
    refs = unique((t[2],(f,n,r)) for f in ["catalog.md","sources.md"] for n,r in md(MATH/f)
                  if (t:=LINK.search("|".join(r))) and t[1] in SUBJECTS)
    old = unique((r["来源ID"],r) for r in table(HERE.parent/"rule-index.tsv"))
    diff(facts,refs,"事实与数学出处")
    diff(facts,old,"事实与正向索引")
    lines = {}
    status = Counter()
    for uid,i in facts.items():
        f,n,r = refs[uid]
        path = FACTS / i["path"]
        item = json.loads(path.read_bytes())
        require(all(i[k]==item[k] for k in ("id","title","kind","scope")) and item["provenance"]
                and all(x["provider"] in catalog["priority"] for x in item["provenance"].values()),uid)
        o = old[uid]
        key = o["键"]
        require(o["数学出处"]==f"{f}:{n}" and o["来源摘要"]==sha(path)[:16],(key,"原件"))
        if i["kind"] in RIE:
            require(modules[key.split(".")[0]]==i["scope"] and key==r[0],key)
        if i["kind"]=="faq":
            require(key==r[0],key)
        if i["kind"]=="characters":
            require(key=="K."+i["title"],key)
        if i["kind"]=="actions":
            require(key==("J." if i["scope"].startswith("剧作家") else "H.")+i["title"],key)
        file,at = o["逐条证明及反例"].split(":")
        stmt = (INV/file).read_text(encoding="utf8").splitlines()[int(at)-1].strip("|")
        require(uid in stmt and hashlib.sha256(stmt.encode()).hexdigest()[:16]==o["行摘要"],key)
        require(key not in lines,key)
        lines[key] = dict(uid=uid,kind=i["kind"],scope=o["范围"],source=o["数学出处"],
                          legacy=o["逐条证明及反例"],proof=[],family=o["共式"])
        status[o["范围"]] += 1
    print("原件",len(lines),dict(status))
    return lines


def assign(lines):
    records = {}
    for ident in ["modules-roles","modules-rules","modules-events","common-faq","common"]:
        f = "propagation-"+ident+".md"
        for i,r in md(INV/f):
            name = r[0]
            ref = f"{f}:{i}"
            if ident.startswith("modules") and re.match(r"^[A-Z]+\+?\.[IRE]\d",name):
                for key in name.split():
                    require(not lines[key]["proof"],key)
                    lines[key]["proof"].append(ref)
            if ident=="common-faq" and re.fullmatch(r"[0-9、–]+",name):
                for part in name.split("、"):
                    pair = part.split("–")
                    for k in range(int(pair[0]),int(pair[-1])+1):
                        key = f"Q{k:03d}"
                        require(not lines[key]["proof"],key)
                        lines[key]["proof"].append(ref)
            if ident=="common" and re.match(r"^[HJ] ",name):
                for act in name.split("，"):
                    side,abbr,*_ = act.split()
                    full = {"横":"横向移动","竖":"竖向移动","斜":"斜向移动","禁移":"禁止移动",
                            "禁友":"禁止友好","禁密":"禁止密谋","禁不安":"禁止不安"}.get(abbr,abbr)
                    full = full.replace("友+","友好+").replace("密+","密谋+").replace("−","-")
                    lines[side+"."+full]["proof"].append(ref)
            if ident=="common" and re.fullmatch(r"(?:[^、 ]+(?:[①②]| 无号)、?)+",name):
                for act in name.split("、"):
                    key = "K."+re.sub("①|②| 无号","",act)
                    lines[key]["proof"].append(ref)
                    if not act.endswith(" 无号"):
                        records[key+"/能力"+str(1 if act.endswith("①") else 2)] = ref
    diff([k for k,v in lines.items() if v["proof"]],[k for k,v in lines.items()
         if v["scope"]!="域外" or v["kind"]=="faq"],"本次逐键分表")
    for k,v in lines.items():
        if v["kind"]!="characters":
            require(len(v["proof"])==1, k)
    print("本次逐键表",sum(bool(v["proof"]) for v in lines.values()),"能力",len(records))
    return records


def source_graph():
    g = json.loads((ALG/"expression-graph.json").read_bytes())["graph"]
    digest = hashlib.sha256(json.dumps(g,ensure_ascii=False,sort_keys=True,separators=(",",":")).encode()).hexdigest()
    require(digest==(HERE.parent/"rule-graph.sha256").read_text().strip(),digest)
    nodes = {int(k.split("/")[2]):k for k in g if k.startswith("节点/")}
    @cache
    def closure(k):
        return {k}.union(*(closure("式/"+target) for _,target,_ in g[k]["calls"]))
    begin = ["F4.公开日历","F4.公开事件","F4.公开身份","F4.公开规则","F4.秘密许可",
             "F2.Valid","G5.初槽","G5.领地","G5.初始身份"]
    base = ["发布"]+["式/"+x for x in begin]
    early = [k for k in nodes.values() if int(k.split("/")[1]) not in {90,91,92,93}]
    raw = set().union(*(closure(k) for k in base+early))
    complete = raw.union(*(closure(k) for k in list(nodes.values())+["有效"]))
    require(len(raw)==487 and len(complete)==513,("作用域",len(raw),len(complete)))
    print("图",len(g),"原始查询静态上界",len(raw),"引用",sum(len(x["calls"]) for x in g.values()))
    return g,nodes,raw,digest


def replay(path,g,nodes,raw):
    z = json.loads(path.read_bytes())
    require(sha(EXE)==z["executable"],"审查对象不同")
    idx = z["index"]
    traces = defaultdict(list)
    changes = []
    def key(x):
        return "式/"+idx[x][0] if isinstance(idx[x],list) else idx[x]
    totals = Counter()
    for m,rows in z["edges"].items():
        last = {}
        for i,node,mode,args,changed,deny,step,effect in rows:
            at = m+"/"+str(i)
            n = nodes[node]
            require(n in raw,n)
            visited = iter(step)
            require(all(x in visited for x in effect),(at,"实参与顺序"))
            totals.update(step=len(step),effect=len(effect),edges=1,denied=deny)
            traces[n].append((m,i,"node"))
            read = set()
            for stage,seen in (("step",step),("effect",effect)):
                for term in sorted(set(seen)):
                    k = key(term)
                    if k.startswith("式/"):
                        require(k in raw, (at,k))
                        traces[k].append((m,i,stage))
                    else:
                        read.add(k)
            for field in list(last):
                if any(name[2:]==field for name in read):
                    changes[last.pop(field)]["nextRead"] = i
            written = set(g[n]["write"]["pre"] + g[n]["write"]["patch"])
            require(set(changed)<=written,(n,set(changed)-written))
            for field in sorted(written):
                if field in last:
                    changes[last.pop(field)]["nextWrite"] = i
                if field in changed:
                    last[field] = len(changes)
                    changes.append(dict(write=at,field=field))
    print("逐步",dict(totals),"实际变化",len(changes),"后续触读",sum("nextRead" in x for x in changes))
    return traces,changes


def bindings(lines,skills,traces,g,raw):
    bindings = unique((r["原键"],(n,r)) for n,r in enumerate(table(ALG/"binding-index.tsv"),2))
    witness = unique((r["原键"],n) for n,r in enumerate(table(ALG/"witness-index.tsv"),2))
    diff(bindings,witness,"正向绑定见证")
    diff(skills,[k for k in bindings if re.fullmatch(r"K\..+/能力[12]",k)],"能力号")
    diff([k for k,v in lines.items() if v["kind"]!="faq" and v["scope"]!="域外"],
         [k for k in bindings if "/" not in k and bindings[k][1]["原类"]=="常量"],"静态父键")
    out = {}
    for k,(i,r) in bindings.items():
        family = k.split("/")[0]
        scope = re.split(r"[./]",k)[0]
        if family in lines and k==family:
            require(lines[k]["uid"]==r["实参或构造依据"],k)
        if r["对应方式"] in {"构造或定理","静态值"}:
            addr = []
            state = r["对应方式"]
        else:
            addr = r["直接读取的实装根或常量坐标"].split()
            require(addr and set(addr)<=set(g), (k,set(addr)-set(g)))
            state = "域外或辅助" if not set(addr)&raw else "未触达"
        events = []
        for origin in addr:
            for m,j,phase in traces.get(origin,[]):
                if scope not in MODULES or m==scope:
                    events.append((phase,m,j,origin))
        if events:
            best = min(events)
            state = {"effect":"效果式调用","node":"同节点","step":"正式式调用"}[best[0]]
        out[k] = dict(binding=i,witness=witness[k],seen=state)
        if k in skills:
            out[k]["ability"] = skills[k]
        if family in lines:
            out[k]["parent"] = family
        if events:
            out[k]["sample"] = best
    print("绑定交集",dict(Counter(r["seen"] for r in out.values())))
    return out


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--out",type=Path)
    parser.add_argument("--evidence",type=Path,default=HERE/"ReviewEdges-interval.json")
    opts = parser.parse_args()
    lines = collect()
    skills = assign(lines)
    g,nodes,raw,digest = source_graph()
    evidence = opts.evidence
    traces,changes = replay(evidence,g,nodes,raw)
    mapped = bindings(lines,skills,traces,g,raw)
    roots = {}
    for name in sorted(g):
        actual = Counter(e[2] for e in traces[name])
        roots[name] = {"scope":name in raw, "steps":dict(actual)}
        for stage in actual:
            roots[name][stage] = next((m,j) for m,j,p in traces[name] if stage==p)
    print("根实读",dict(Counter("effect" if "effect" in r else "step" if "step" in r else
          "node" if "node" in r else "未触达" if r["scope"] else "域外或辅助" for r in roots.values())))
    print("写入后续",dict(Counter("下一读" if "nextRead" in c else "覆写" if "nextWrite" in c
                                     else "到界" for c in changes)))
    report = dict(executable=sha(EXE),graph=digest,trace=sha(evidence),sources=lines,
                  addresses=mapped,roots=roots,changes=changes)
    if opts.out:
        with opts.out.open("x",encoding="utf8") as f:
            json.dump(report,f,ensure_ascii=False,separators=(",",":"))
            f.write("\n")

if __name__=="__main__":
    main()
