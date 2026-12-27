"""对冻结来源逐行独立解释，比较实际装配的 V 树。仅审计使用。"""
from sources import home,require,locked,export,digest,resolve
from collections import defaultdict
from pathlib import Path
from copy import deepcopy
import json,re,sys,csv

def atom(v):
    tag,x=next(iter(v.items()))
    if tag in ("n","b"):return x["v"]
    if tag=="key":return x["value"]
    if tag=="just":return atom(x["x"] if "x" in x else next(iter(x.values())))
    if tag=="null":return None
    if tag=="many":return [atom(y) for y in x["xs"]]
    if tag=="pair":return atom(x["x"]),atom(x["y"])
    raise ValueError(tag)
def parts(x):
    while isinstance(x,tuple):
        yield x[0]
        x=x[1]
    yield x
def slot_values(spec):
    if spec=="∅":return []
    x=re.findall("([^①②表里]+)([①②表里])",spec)
    require("".join(k+m for k,m in x)==spec,"未知身份配置 "+spec)
    faces={m:k for k,m in x if m in "表里"}
    out=[((k,None),{"①":1,"②":2}[m]) for k,m in x if m in "①②"]
    if faces:out.append(((faces.get("表","平民"),faces.get("里","平民")),1))
    return out
def expected(k,meta,fields):
    scope,name=k.split(".")
    if scope=="K":
        title,start,ban,attrs,limit,powers=meta
        return "characters",[title,[] if start=="见特性" else start.split("/"),[] if ban=="无" else ban.split(),
            attrs.split(),None if limit=="X" else int(limit),[] if powers=="∅" else [(int(a.rstrip("轮")),a.endswith("轮")) for a in powers.split("、")]]
    if scope in ("J","H"):
        tag="授予" if name in ("希望+1","绝望+1") else "AHR" if k in ("J.友好+1","H.不安+2") else "基础"
        return "actions",[scope,name,int(fields.get("count",1)),fields.get("oncePerLoop")=="是",tag]
    if name[0]=="E":return "incidents",[scope,k,meta[0]]
    if name[0]=="I":
        title,limit,traits=meta
        ts=re.findall("必定无视友好|傀儡无视友好|无视友好|不死",traits)
        require(("".join(ts) or "∅")==traits,k)
        return "identities",[scope,k,title,{"∞":None,"①":1,"②":2}[limit],ts]
    side,title,spec=meta
    return "rules",[scope,k,side=="Y",title,slot_values(spec)]

def subfield(field,src,base):
    # 零起积坐标。只保留有来源依据的正规化。角色名以锁定的卡 ID 对应简体记号。
    if field=="角色名":
        title=src.split("\n")[0].replace("學","学").replace("A.I.","AI")
        require(title==base[0],"卡名 "+title)
        return 0,title,"同一事实 ID 的规范卡名"
    if field=="初始区域":return 1,[] if src=="见特性" else src.split("（")[0].split("/"),"初区列"
    if field=="禁行区域":return 2,[] if src=="无" else src.split(),"禁行列"
    if field=="属性":return 3,src,"属性列"
    if field=="不安限度":return 4,None if src=="X(见特性)" else int(src),"X 取制作附参"
    if field=="ruleType":return 2,src=="Y","主线标志"
    if field=="identityCounts":return 4,slot_values("".join(k+v for k,v in src.items())),"普通槽及表里"
    if field=="identityConfigurationText":
        require(src=="传谣人1","配置文本")
        return 4,[(("传谣人",None),1)],"BTX+.R13 文本配置"
    if field=="max":return 3,{"①":1,"②":2}[src],"表上限"
    if field=="traits":return 4,re.findall("必定无视友好|傀儡无视友好|无视友好|不死","".join(src.split())),"去换行再分词"
    if field=="count":return 2,int(src),"同种张数"
    if field=="oncePerLoop":return 3,src=="是","特殊另取 G6.回收" if src not in ("是","否") else "轮限"
    raise ValueError(field)

def source_map(req,old,raw):
    indexes=defaultdict(int)
    record={}
    rows={}
    def add(key,path,note,value):
        require(key not in record,"重复 "+key)
        record[key]=[key,old[key][0],old[key][2],req[key][1],path,note,digest(value)]
    for k,(kind,loc,payload,src,sha) in req.items():
        if kind!="常量":continue
        doc=(Path("..")/src).read_bytes()
        require(digest(doc)==sha,"版本 "+k)
        fact=json.loads(doc)
        uid,*meta=json.loads(payload)
        require(uid==fact["id"],"事实 ID "+k)
        name,want=expected(k,meta,fact["fields"])
        pos=indexes[name]
        indexes[name]+=1
        actual=raw[name]["many"]["xs"][pos]
        fields=list(parts(atom(actual)))
        require(want==fields,"行错绑 "+k+" "+str((want,fields))[:200])
        root=name+"/many/xs/"+str(pos)
        rows[k]=root,actual,meta
        add(k,root,uid,actual)
    require(all(len(raw[name]["many"]["xs"])==n for name,n in indexes.items()),"表长")
    for k,(kind,loc,payload,*_) in req.items():
        if kind!="常量字段":continue
        parent,field=k.split("/")
        if field=="特性":continue
        root,actual,meta=rows[parent]
        require(loc==req[parent][3],"字段来源 "+k)
        i,want,reason=subfield(field,json.loads(payload),meta)
        path="/pair/y"*i
        node=resolve(actual,path)
        if "pair" in node:
            path+="/pair/x"
            node=resolve(actual,path)
        got=atom(node)
        require(want==got,"字段错绑 "+k+" "+str((want,got))[:230])
        add(k,root+path,reason,node)
    require(len(record)==869,"静态行数")
    reverse={v[4]:k for k,v in record.items()}
    require(len(record)==len(reverse),"反查不唯一")
    return record
def main():
    req,old=locked()
    data,sha=export()
    raw=dict(data["constant"])
    rows=source_map(req,old,raw)
    print("表及字段",len(rows),sha,flush=True)
    for name,op in (("交换两行","swap"),("少一行","omit"),("禁密轮限","once")):
        m=deepcopy(raw)
        a=m["actions"]["many"]["xs"]
        if op=="swap":a[1],a[2]=a[2],a[1]
        elif op=="omit":a.pop()
        else:
            item=next(x for x in a if list(parts(atom(x)))[:2]==["H","禁止密谋"])
            resolve(item,"/pair/y"*3+"/pair/x/b")["v"]=True
        try:source_map(req,old,m)
        except (ValueError,IndexError) as e:print("检出",name,str(e)[:75])
        else:raise AssertionError(name)
    if "--record" in sys.argv:
        with (home/"constant-paths.tsv").open("w",encoding="utf8",newline="") as f:
            w=csv.writer(f,delimiter="\t",lineterminator="\n")
            w.writerow(["原键","类别","勘误后","独立位置","实装路径","解释","V摘要"])
            w.writerows(rows.values())
if __name__=="__main__":main()
