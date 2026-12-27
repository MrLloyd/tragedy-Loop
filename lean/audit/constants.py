"""常量提取与逐项反查。只处理字段，不生成阶段式。"""
from inventory import c, DATA, verify, original
from pathlib import Path
import sys, json, re
from collections import defaultdict

TARGET=Path(__file__).parents[1]/"Model"/"Tables.lean"


def q(v):
    return json.dumps(v,ensure_ascii=False)


def encode(key,row):
    _,uid,*rest=row
    m,code=key.split(".")
    if m=="K":
        name,start,banned,attrs,limit,abilities=rest
        starts=[] if name=="手下" else start.split("/")
        bans=[] if banned=="无" else banned.split()
        limit="none" if limit=="X" else "some "+limit
        items=[f"({x.rstrip('轮')}, {q(x.endswith('轮'))})" for x in abilities.split("、") if x!="∅"]
        return "Character", [q(uid),q(name),q(starts),q(bans),q(attrs.split()),limit,"["+", ".join(items)+"]"]
    head=[q(key),q(uid)]
    if m in ("H","J"):
        availability="授予" if code in ("绝望+1","希望+1") else "AHR" if key in ("J.友好+1","H.不安+2") else "基础"
        limited=code in (("禁止移动","友好+2","不安-1","不安+2") if m=="H" else ("斜向移动","密谋+2","绝望+1"))
        fields=original(key,row)[2]
        copies=2 if key=="J.不安+1" else 1
        assert int(fields.get("count",copies))==copies
        if fields.get("oncePerLoop") in ("是","否"):
            assert limited==(fields["oncePerLoop"]=="是"),key
        return "Action", head+[str(copies),q(limited),q(availability)]
    if code.startswith("E"):
        return "Incident",head+[".«"+rest[0]+"»"]
    if code.startswith("I"):
        name,cap,traits=rest
        ts=re.findall("必定无视友好|傀儡无视友好|无视友好|不死",traits)
        assert ("".join(ts) or "∅")==traits
        return "Identity",head+[q(name),{"①":"some 1","②":"some 2","∞":"none"}[cap],q(ts)]
    side,name,raw=rest
    slots=[]
    pair={}
    parts=re.findall(r"([^①②表里]+)([①②表里])",raw)
    assert ("".join(x+y for x,y in parts) or "∅")==raw
    for role,mark in parts:
        if mark in "表里":
            pair[mark]=role
        else:
            slots.append(f"(⟨{q(role)}, none⟩, {1 if mark=='①' else 2})")
    if pair:
        slots.append(f"(⟨{q(pair.get('表','平民'))}, some {q(pair.get('里','平民'))}⟩, 1)")
    return "Rule",head+[q(side=="Y"),q(name),"["+", ".join(slots)+"]"]


def render():
    lines=["import Model.Types","","-- 离线提取自锁定常量，变更须复核原字段。","namespace Forward.Tables",""]
    groups=defaultdict(list)
    keys={}
    for i,(key,row) in enumerate(c.constants().items()):
        kind,fields=encode(key,row)
        ident="entry"+str(i+1)
        keys[key]=row[1:]
        lines.append(f"def {ident} : {kind} := ⟨"+", ".join(fields)+f"⟩ -- {key}")
        groups[kind].append(ident)
    expected={k:json.loads(v) for k,t,_,v,*_ in (r.split("\t") for r in DATA.read_text("utf8").splitlines()) if t=="常量"}
    assert keys==expected
    # 牌表枚举与公开名称必须按锁定事件逐一相等，不能仅比较构造子。
    names={row[1] for k,row in expected.items() if re.fullmatch(r"[A-Z+]+\.E[0-9]+",k)}
    source=TARGET.with_name("Types.lean").read_text("utf-8-sig")
    body=source.split("def EventName.text",1)[1].split("\n\n",1)[0]
    pairs=re.findall(r'\.«([^»]+)» => "([^"]+)"',body)
    assert names and sorted(pairs)==sorted((n,n) for n in names), "事件名称与锁定表不一致"
    print("事件名称",len(pairs))
    for kind,items in groups.items():
        table=dict(Rule="rules",Character="characters",Action="actions",Identity="identities",Incident="incidents")[kind]
        lines.append(f"\ndef {table} : List {kind} := [\n  "+",\n  ".join(", ".join(items[i:i+8]) for i in range(0,len(items),8))+"]")
        print(kind,len(items))
    return "\n".join(lines)+"\n\nend Forward.Tables\n"


if __name__=="__main__":
    verify()
    text=render()
    if "--export" in sys.argv:
        TARGET.write_text(text,"utf8")
    if TARGET.read_text("utf8")!=text:
        raise SystemExit("Lean 常量与来源不一致")
