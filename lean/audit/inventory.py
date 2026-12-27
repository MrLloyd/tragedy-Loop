"""只读来源。条款、字段及引用独立于 Lean 声明表。"""
import collections
import hashlib
import json
import re
import sys
from pathlib import Path
from baseline import ROOT, verify

sys.path.insert(0, str(ROOT))
from verification import catalog as c

BASE = Path(__file__).parent
DATA = BASE / "requirements.tsv"
KIND = dict(I="identities", R="rules", E="incidents", K="characters", H="actions", J="actions")


def original(key, row):
    kind = key[0] if key[1] == "." else key.split(".")[1][0]
    path = ROOT / "facts/data" / KIND[kind] / (row[1] + ".json")
    raw = path.read_bytes()
    digest = hashlib.sha256(raw).hexdigest()
    value = json.loads(raw)
    assert value["id"] == row[1]
    return path.relative_to(ROOT).as_posix(), digest, value["fields"]


def inventory():
    out = {}
    def add(key, kind, src, detail, target="", args=""):
        if not detail or key in out:
            raise ValueError(key)
        out[key] = [kind, src, str(detail), target, args]

    entries = c.constants()
    refs = c.references()
    # 局部引用不能把被引声明的其他效果一起引入。
    limits = {"HSA.I4":"仅第一项","WM.I9":"仅 J5","LL.I5":"仅授牌",
              "AHR.I5":"仅授牌","AHR.E1":"仅效果，门槛减一","MZ.E10":"仅效果，重复当事人另检"}
    origin = {r[0]: (n, r[-1]) for n,r in c.rows("coverage/catalog") if c.ITEM.fullmatch(r[0])}
    assert set(origin) == {k for k in entries if c.ITEM.fullmatch(k)}
    for key, row in entries.items():
        path,digest,fields = original(key,row)
        if key in origin:
            line, version = origin[key]
            assert digest[:16] == version, key
            loc = f"coverage/catalog:{line} "
        else:
            loc = ""
        loc += ("coverage/sources" if key[:2] in ("J.","H.") else "foundation/constants")+f":{row[0]}"
        add(key,"常量",loc, json.dumps(row[1:],ensure_ascii=False),path,digest)
        for field,val in fields.items():
            if field in ("abilities", "友好能力"):
                for i,v in enumerate(val,1):
                    add(f"{key}/能力{i}","计算",path, json.dumps(v,ensure_ascii=False),field,"实际持有者、能力号、阶段、冻结盘")
            elif field == "effect" and val:
                for i,v in enumerate(filter(str.strip,re.split(r"[；。\n]",val)),1):
                    add(f"{key}/效果{i}","计算",path,v,field,"调用配置、触发实例、冻结盘")
            elif val:
                add(f"{key}/{field}","常量字段",path,json.dumps(val,ensure_ascii=False))
        if ".I" in key:
            if key in c.EMPTY_ABILITY:
                assert not fields.get("abilities")
                add(key+"/能力","已核空",loc,"模组身份式无额外能力，保留特性与上限")
            else:
                assert fields["abilities"],key
        if key in refs:
            chain=[key]
            while chain[-1] in refs:
                to=refs[chain[-1]]
                assert to not in chain and to in entries
                chain.append(to)
            var={"R":"所选规则","I":"实际持有卡","E":"当事人、预定实例"}[key.split(".")[1][0]]
            add(key+"/引式","引用",loc," → ".join(chain),refs[key],key.split(".")[0]+"、"+var+"、阶段、世界、冻结盘，"+limits.get(key,"限原式指明分句"))

    for k, targets in {**c.RULINGS,"+答":["G9","BTX+.I6"]}.items():
        add(k,"计算","coverage/index","项目裁定" if k[0]!="+" else "十周年转换与答题"," ".join(targets))
    clauses = dict(c.clauses())
    for key,(file,n,part) in clauses.items():
        section=key.split("/")[0]
        if section not in out:
            add(section,"说明",file,"章节定位，计算另按子句展开")
        line=c.lines(file)[n-1]
        kind="计算"
        if c.lines(file)[n:n+1] and c.lines(file)[n].startswith("|---"):
            kind="说明"
        elif section in ("F5",) or line.startswith(("证明：","复算 FS","- V(","验收在 Reach")):
            kind="证明"
        elif section=="F1" and n in (5,7,9):
            kind="类型"
        elif part.strip().startswith(("FAQ ","依据 B","V(")):
            kind="说明"
        add(key,kind,f"{file}:{n}",part.strip())
    for row in (ROOT/"verification/clauses.tsv").read_text("utf8").splitlines():
        k,ns,*_=row.split("\t")
        for n in ns.split():
            assert k+"/"+n in clauses
    assert not c.inventory()-out.keys()
    assert len([k for k in out if k.startswith("K.") and "/能力" in k])==46
    return out


def render(rows):
    return "\n".join("\t".join(v.replace("\n","\\n").replace("\t","\\t") for v in (k,*row))
                     for k,row in rows.items())+"\n"


if __name__=="__main__":
    verify()
    rows=inventory()
    if sys.argv[1:]==["--export"]:
        DATA.write_text(render(rows),"utf8")
    expected=DATA.read_text("utf8")
    if expected!=render(rows):
        raise SystemExit("清单漂移，先复核差异")
    print(collections.Counter(r[0] for r in rows.values()))
    if len(sys.argv)>1 and not sys.argv[1].startswith("--"):
        print(render({k:r for k,r in rows.items() if k.split("/")[0]==sys.argv[1] or sys.argv[1] in (k,*r)}))
