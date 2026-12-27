"""只拆分当前严格核验缺口以便审阅，不生成计算绑定或改变验收。"""
from pathlib import Path
from collections import Counter
import sys

root=Path(__file__).resolve().parent


def rows(name):
    for row in (root/(name+".tsv")).read_text("utf-8-sig").splitlines():
        yield row.split("\t")


# 只列人工逐项看过的片段。证明义务仍需追到定理，说明仍需复核是否含生效条件。
notes={
    "来源引注":"F2/16.1 G5/7.1 G6/21.2 G6/21.3 G7/52.1 G8/77.1 G9/96.1",
    "记号与说明":"F2/21.8 F2/32.5 F9/43.4 F9/43.5 F8/76.2 F8/76.12 G6/21.4 G6/21.5 G6/21.6 G6/43.1 G6/44.1 G7/52.5 记法与共同证明/7.1 记法与共同证明/7.2 记法与共同证明/7.7",
    "类型与基础运算":"F7/58.1 F7/58.2 F7/58.3 F7/58.4 F7/58.5 F7/60.1 F7/60.2 F7/60.3 F7/60.4 F7/60.5 F7/64.1 F7/65.1 F7/66.1 F7/67.1 F7/68.1 F7/69.1 F8/76.1 F8/84.2 F8/84.3 G3/47.1",
    "证明与示例":"F2/21.10 F7/60.6 F7/60.7 F7/71.1 F7/71.2 F7/71.3 F7/71.4 F7/71.5 F7/71.6 F7/71.7 G3/65.5 G3/65.6 记法与共同证明/9.1 记法与共同证明/9.2 记法与共同证明/9.3 记法与共同证明/9.4 记法与共同证明/9.5 记法与共同证明/9.6 记法与共同证明/9.7",
    "可达性与不变量":"F8/76.3 F8/76.4 F8/76.5 F8/76.6 F8/76.7 F8/76.8 F8/76.9 F8/76.10 F8/76.11 F8/78.1 F8/80.1 F8/81.1 F8/82.1 F8/84.5"
}


def report():
    classes={k:t for t,items in notes.items() for k in items.split()}
    assert len(classes)==sum(len(items.split()) for items in notes.values())
    bound={row[0] for name in ("bindings","projections","instances","branches") for row in rows(name)}
    pending={k:(src,v) for k,t,src,v,*_ in rows("requirements")
             if t in ("计算","引用","常量","常量字段") and k not in bound}
    assert not classes.keys()-pending.keys(),classes.keys()-pending.keys()
    data=[(k,classes.get(k,"分支待核"),*fields) for k,fields in pending.items()]
    print("总缺口",len(data),dict(Counter(r[1] for r in data)))
    return "".join("\t".join(r)+"\n" for r in data)


if __name__=="__main__":
    target=root/"gaps.tsv"
    out=report()
    if "--export" in sys.argv:
        target.write_text(out,"utf8")
    if target.read_text("utf8")!=out:
        raise SystemExit("缺口记录漂移")
