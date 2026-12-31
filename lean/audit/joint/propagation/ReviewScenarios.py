"""独立复算第四层有限反模型。逐行关联旧规格、同版复验与原窗口，保留失败。"""
import argparse
import contextlib
import io
import itertools
import json
from pathlib import Path
import re
import sys

from ReviewFault import EXE,HERE,ROOT,require,sha

sys.path.insert(0,str(HERE.parent))
import rule_index


def subsets(n):
    return [frozenset(j for j in range(n) if i>>j & 1) for i in range(1<<n)]


def finite():
    masks=subsets(3)
    shrink=replace=0
    missing=outside=0
    for goal,old,new in itertools.product(masks,repeat=3):
        if new<=old:
            shrink+=1
            require((goal&old==goal&new)==(not goal&(old-new)),"收缩差集")
    for goal,parent,a,b,c in itertools.product(masks,repeat=5):
        replace+=1
        children=a|b|c
        left=goal&parent
        right=goal&children
        require((left==right)==(left<=children and right<=parent),"父子双向")
        missing+=int(bool(left-right))
        outside+=int(bool(right-left))
        if parent<=children and not right:
            require(not left,"由全部已覆盖子支上推")
    require((shrink,replace)==(216,32768),"有限域漏项")
    require(missing and outside,"未检出单边覆盖")
    paths={"整步":[("u","v")],"分步":[("u",),("v",)]}
    def cuts(seq,goal):
        return [i for i in range(len(seq)+1) if sum(seq[:i],())==goal]
    old={k:cuts(v,("u",)) for k,v in paths.items()}
    new={k:cuts(v,("u","v")) for k,v in paths.items()}
    require(old=={"整步":[],"分步":[1]} and new=={"整步":[1],"分步":[2]},"两次非空整步差集")
    require(cuts([("u",),(),("v",)],("u",))==[1,2],"静默切点")
    require(old["分步"] and all(i<2 for i in old["分步"]) and 2 in new["分步"],"有切点但未发 v")
    stock=[(i,j,k) for i,j,k in itertools.product(range(3),repeat=3) if len({i,j,k})==3]
    require(len(stock)==6 and not [x for x in stock if 2 not in x],"三通二")
    require(not [x for x in stock if x[0]==x[1]==0],"局部缺口")
    amounts={"独立":[[1,1]],"一耗两果":[[1]],"替代":[[1,0]]}
    demand={k:min(map(sum,v)) for k,v in amounts.items()}
    offers={"原额":1,"期内补给":1+1,"跨期":1+1}
    failures=[(k,i) for k,d in demand.items() for i,s in offers.items() if d>s]
    require(failures==[("独立","原额")],"次数重复计数")
    # 因果来源可能合成，直接失败不能上推。试过的值仅为实际可行集的子集。
    ways=[(a,b) for a,b in itertools.product(range(2),repeat=2) if a+b==2]
    require(ways==[(1,1)] and not {3}&set(range(3)) and {3}&set(range(4)) and
            not {3}&{0,2} and set(range(3))<set(range(4)),"组合可达性与放宽")
    # 逐写法先投影与先按键去重的反例。辅助标号先消去会伪造交集。
    w=[("w0","类A","键",0),("w1","类A","键",1),("w2","类B","键",1)]
    require({x[2] for x in w if x[3]}=={x[2] for x in w[1:2]} and
            len([x for x in w if x[3]])==2,"同键掩盖写法")
    aux={("p",0),("p",1)}
    left={x for x in aux if x[1]==0}
    right=aux-left
    require(not left&right and {x[0] for x in left}=={x[0] for x in right},"先投影误拼接")
    return dict(shrink=shrink,replace=replace,missing=missing,outside=outside,
                before=old,after=new,demand=demand,offers=offers,onlyConflict=failures)


def names(change,spec):
    path=ROOT.parent/"openspec/changes"/change/"specs"/spec/"spec.md"
    return re.findall(r"^#### Scenario: (.*)$",path.read_text("utf8"),re.M)


def audit():
    original=json.loads((HERE/"recheck.json").read_bytes())
    require(original["实测"]["程序"]==sha(EXE),"入口变化")
    cases=original["验收"]
    require(cases["ruleCases"]["返回"]==0 and cases["stageCases"]["返回"]==0,"原规则脚本")
    for key,file in [("ruleCases","rule-results.txt"),("stageCases","stage-cases.txt")]:
        require(cases[key]["输出"]==(HERE.parent/file).read_text("utf-8-sig").splitlines(),file)
    old=(HERE.parent/"history-cases.txt").read_text("utf-8-sig").splitlines()
    actual=cases["historyCases"]["输出"]
    changes=[]
    for i,(x,y) in enumerate(zip(old,actual,strict=True),1):
        if x!=y:
            require(y.replace("同目标沿用","同目标重建").replace("连续追加、同目标、","")==x,
                    ("历史差异未解释",i))
            changes.append(i)
    require(len(changes)==37 and cases["historyCases"]["返回"]==0 and
            not cases["historyCases"]["与封存逐行相同"],"历史封存状态")
    rows=cases["ruleCases"]["输出"]
    windows=[]
    ref=[(i,r) for i,r in enumerate(rows,1) if "提示=" in r]
    for i,line in enumerate((HERE/"BoundedInputs.jsonl").read_bytes().splitlines(),1):
        case=json.loads(line)
        for t,s in enumerate(case["checks"],1):
            tag=f'{case["name"]} {s["start"]}–{s["finish"]}'
            lines=[]
            for fast in ([True,False] if s["both"] else [True]):
                no,r=ref.pop(0)
                require(r.startswith(f'{tag} 提示={str(fast).lower()} '),("原窗口",i,t,no))
                num=int(re.search("停点=([0-9]+)",r)[1])
                require((num>0)==s["present"] and (s["count"] is None or s["count"]==num),tag)
                lines.append(no)
            windows.append(dict(input=[i,t],tag=tag,lines=lines,seat=s["query"]["audience"],
                                result=s["present"],stops=num))
    require(not ref and len(windows)==55 and i==27,"窗口覆盖")
    # 复用旧脚本对只读原件的三处删前提/改来源的独立故障检查。
    out=io.StringIO()
    with contextlib.redirect_stdout(out):
        rule_index.mutations(rule_index.rule_rows(),rule_index.facts())
    fifth=names("prove-joint-rule-pruning","joint-rule-pruning")
    fourth=names("prove-joint-pruning","joint-pruning")
    sixth=names("implement-joint-rule-pruning","joint-history-search")
    sections=(HERE.parent/"rule-verification.md").read_text("utf8").split("## 第二轮反例逐组复验")[1]
    second=[s.split("|")[1] for s in sections.splitlines() if s.startswith("|")][2:]
    require(list(map(len,[fourth,fifth,second,sixth]))==[16,17,11,19],"场景范围变化")
    failed={k:dict(exit=v.get("返回"),error=v.get("错误")) for k,v in cases.items()
            if v.get("返回")!=0 or "错误" in v}
    return dict(executable=sha(EXE),recheck=sha(HERE/"recheck.json"),source=sha(Path(__file__)),
                inputs=sha(HERE/"BoundedInputs.jsonl"),rules=sha(HERE.parent/"rule-results.txt"),
                history=sha(HERE.parent/"history-cases.txt"),during=original["期间变更"],
                failed=failed,historyChanged=changes,windows=windows,mutations=out.getvalue().splitlines(),
                groups=[fourth,fifth,second,sixth],abstract=finite())


if __name__=="__main__":
    opts=argparse.ArgumentParser()
    opts.add_argument("--out",type=Path,required=True)
    result=audit()
    with opts.parse_args().out.open("x",encoding="utf8") as h:
        json.dump(result,h,ensure_ascii=False,indent=2)
        h.write("\n")
    print(list(map(len,result["groups"])),len(result["windows"]),result["failed"])
