"""复用正向制作反例。仅记录 Session.visit 实际进入 RawSupport.reject 的表达实参和读序。"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess as sp
import sys
from tempfile import TemporaryDirectory

from ReviewFault import HERE,ROOT,BUILD,EXE,sha,objects,require,lock
from ReviewEdges import index,trace,monitor

sys.path.insert(0,str(ROOT/"audit/algebra"))
import review_flow as ref

SRC=HERE/"ReviewConstruction.lean"
OBS=["Calculus/Eval","Protagonist/RawSupport"]
SEATS=["0","1","2","joint"]


def samples():
    rows=[*ref.casting(),*ref.constraints()]
    require(len(rows)==33,"原正向对照数")
    base=[ref.card("职员","主谋","都市"),ref.card("男学生","传谣人","学校")]
    mobs=[ref.card(a,"暴徒",z) for a,z in [("女学生","学校"),("护士","医院"),("巫女","神社")]]
    for i in range(4):
        roster=[ref.card("医生","亲友","医院"),*base,*mobs[:i]]
        rows.append((f"FS.R5 暴徒 {i}",ref.script("FS",1,[5],roster,b=i),i<3))
    # 两个 MC 反例的日历天数不同，额外给出同日历的合法制作以单独检验角色限制。
    mc=next(c for n,c,_ in rows if n=="MC 真实当事 2")
    actors=[ref.card("医生","愚者","医院"),ref.card("男学生","传谣人","学校"),
            ref.card("职员","偏执狂","都市"),ref.card("女学生","双胞胎","学校"),
            ref.card("护士","亲友","医院")]
    calendar=[dict(x,actor=a) for x,a in zip(mc["calendar"],["医生","女学生"],strict=True)]
    rows.append(("MC 另两日",dict(ref.script("MC",1,[6,7],actors,calendar),days=2),True))
    no_days=[ref.card("医生","杀人狂","医院",source="MC.R9"),
             ref.card("护士","杀人狂","医院",source="MC.R10"),
             ref.card("男学生","亲友","学校"),ref.card("职员","主谋","都市")]
    rows.append(("MC 无预定",dict(ref.script("MC",5,[9,10],no_days),days=2),True))
    def key(c):
        return tuple(c.get(k) for k in ["m","talk","loops","days","d"])+tuple(
            (e["day"],e["title"],e["note"]) for e in c["calendar"])
    for name,c,legal in rows:
        choices=[d for _,d,v in rows if v and key(c)==key(d)]
        other=next(d for _,d,v in rows if v and c["m"]==d["m"])
        yield dict(name=name,candidate=c,legal=legal,same=bool(choices),
                   header=c if legal else choices[0] if choices else other)


def stamp():
    files=[Path(__file__),SRC,HERE/"ReviewEdges.py",Path(ref.__file__),
           *(BUILD/"ir"/(m+".c") for m in OBS)]
    state=lock()|{p.relative_to(ROOT).as_posix():sha(p) for p in files}
    return hashlib.sha256(json.dumps(state,sort_keys=True).encode()).hexdigest()


def execute(td,probe,data):
    lines=objects()
    if probe:
        for m in OBS:
            code=(BUILD/"ir"/(m+".c")).read_text("utf8")
            body=(trace(code) if m==OBS[0] else
                  monitor(code,"l_Joint_RawSupport_reject",2,"uint8_t",2))
            src=td/(m.split("/")[-1]+".c")
            src.write_text(body,encoding="utf8")
            obj=src.with_suffix(".o")
            sp.run(["leanc","-O2","-c",src,"-o",obj],cwd=ROOT,check=True)
            i,=[i for i,s in enumerate(lines) if ("/"+m+".c.o") in s.replace("\\\\","/").replace("\\","/")]
            lines[i]='"'+obj.as_posix()+'"'
    source=td/"ReviewConstruction.lean"
    source.write_text(SRC.read_text("utf8")+
        "\ndef main : IO Unit := Audit.ReviewConstruction.checkInput\n",encoding="utf8")
    rsp=td/"cases.rsp"
    rsp.write_text("\n".join(lines)+"\n",encoding="utf8")
    c=source.with_suffix(".c")
    binary=td/("review-probe.exe" if probe else "review.exe")
    sp.run(["lean","-R",td,"-c",c,source],cwd=ROOT,check=True,
           env=dict(os.environ,LEAN_PATH=str(BUILD/"lib/lean")))
    sp.run(["leanc","-O2","-o",binary,c,"@"+str(rsp)],cwd=ROOT,check=True)
    p=sp.run([binary],cwd=ROOT,input=data,stdout=sp.PIPE,timeout=900,
             env=dict(os.environ,REVIEWLOG=str(td/"events.log")))
    require(p.returncode==0,(p.returncode,p.stdout[-450:]))
    return [json.loads(row) for row in p.stdout.splitlines()]


def logs(path):
    events=None
    with path.open("rb") as f:
        for item in f:
            p=item[:1]
            x=item[1:].rstrip(b"\r\n").decode()
            if p==b">":
                require(x=="2" and events is None,"重复开始")
                events=[]
            elif p==b"=":
                require(events is not None and x in ("0","1"),"提前判断未返回")
                yield int(x),events
                events=None
            elif p==b"+":
                k,v=x.split("\t")
                events.append((k,v))
            elif p==b"-":
                events.append(x)
            else:
                raise ValueError(item[:200])
    require(events is None,"日志截断")


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--out",type=Path,required=True)
    opts=parser.parse_args()
    manifest=stamp()
    rows=list(samples())
    data=b"".join(json.dumps(r,ensure_ascii=False).encode()+b"\n" for r in rows)
    with TemporaryDirectory(dir=HERE) as path:
        td=Path(path)
        raw=execute(td,False,data)
        require(raw==execute(td,True,data),"插桩改变输出")
        iterator=logs(td/"events.log")
        table,intern=index()
        for row,source in zip(raw,rows,strict=True):
            require(row["name"]==source["name"],"原顺序")
            row["trace"]={}
            for seat in SEATS:
                reject,events=next(iterator)
                require(bool(reject)!=row["legal"],"实际原串排除")
                names=[x[0] for x in events if type(x)==tuple]
                require("F2.Valid" not in names and "F4.秘密许可" in names,"读点错误")
                require(("F2.角色" in names)==(row["same"] and row["slots"]),"守卫次序")
                row["trace"][seat]=[intern(x) for x in events]
        require(next(iterator,None) is None,"额外访问")
    require(stamp()==manifest,"对象不一致")
    idx=[x if type(x)==str else [x[0],json.loads(x[1])] for x in table]
    out=dict(executable=sha(EXE),manifest=manifest,sample=hashlib.sha256(data).hexdigest(),
             rows=raw,index=idx,probeEqual=True)
    with opts.out.open("x",encoding="utf8") as f:
        json.dump(out,f,ensure_ascii=False,separators=(",",":"))
        f.write("\n")
    print(len(raw),"组，保留",sum(x["legal"] for x in raw),"同头",sum(x["same"] for x in raw))


if __name__=="__main__":
    main()
