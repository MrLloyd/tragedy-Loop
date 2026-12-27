"""按来源逐项核对已审子句、程序可达性与定义内的具体条件。"""
from pathlib import Path
import re


def verify_branches(root, ds, reached, available):
    def require(cond, key):
        if not cond:
            raise ValueError("子句 " + key)
    sources={}
    rows={}
    expressions={}
    selectors=set()
    for line in (root/"branches.tsv").read_text("utf-8-sig").splitlines():
        k,selector,*parts=line.split("\t")
        require(k in available and k not in rows and selector and parts,k)
        evidence=[]
        for part in parts:
            fn,needle=part.split("=",1)
            name="Forward."+fn
            require(name in reached and name in ds and not ds[name]["theorem"],k+" "+fn)
            path=Path(ds[name]["module"].replace(".","/")+".lean")
            if path not in sources:
                sources[path]=path.read_text("utf-8-sig")
            src=sources[path]
            if name not in expressions:
                names=[fn]+([fn[7:]] if fn.startswith(("Config.","Tables.")) else [])
                start=re.search(r"^def (?:"+"|".join(map(re.escape,names))+r")\b",src,re.M)
                require(start,k+" 未找到 "+name)
                body=re.split(r"^(?:def |end |inductive |structure |namespace |abbrev )",src[start.end():],maxsplit=1,flags=re.M)[0]
                expressions[name]=(body,src.count("\n",0,start.end())+1)
            body,n=expressions[name]
            require(needle and body.count(needle)==1,k+" 声明/"+name+" 非唯一分支 "+part)
            evidence.append([name,needle,path.as_posix(),n+body.count("\n",0,body.index(needle)),ds[name]["digest"]])
        label=evidence[0][0]+"/"+selector
        require(label not in selectors,k+" 重复特化 "+label)
        selectors.add(label)
        rows[k]=[label,evidence]
    for i,m in enumerate(("FS","BTX","BTX+","MZ","MC","HSA","WM","AHR","LL"),47):
        k=f"F9/{i}.1"
        require(rows[k][0]=="Forward.Config.switchOK/开关矩阵/"+m,k)
    return rows
