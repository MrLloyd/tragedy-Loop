"""核对九配置逐页票据。程序退出后仅保留各页计数和回复摘要。"""
import argparse
from collections import Counter
from datetime import datetime
import json
from pathlib import Path
import subprocess as sp
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "suffix-histories"))
import compare
from compare import check, guard, paths, sha, workloads


def pages(probe, args, tmp):
    fixture = tmp/"rows.jsonl"
    for key, reqs, ref in workloads():
        guard(args)
        fixture.write_bytes(b"".join(reqs))
        lines = compare.run(probe,fixture,args).splitlines(keepends=True)
        check(len(lines)==2*len(reqs), (key,"行数"))
        rows = []
        for i, req in enumerate(reqs):
            reply, data = lines[2*i:2*i+2]
            d = json.loads(data)
            status = json.loads(reply)["status"]
            counts = Counter(d.pop("tickets"))
            rows.append(dict(d,counts=dict(counts),status=status,reply=sha(reply)))
        yield dict(id=key, pages=rows)
        print(key,len(rows),flush=True)


def verify(row, job):
    key, reqs, ref = job
    check(row["id"] == key and len(row["pages"]) == len(reqs), "样本")
    old = {}
    for i,(q,page) in enumerate(zip(reqs,row["pages"],strict=True)):
        v = 1 if i==0 else 2 if i<len(ref)+2 else 3
        stale = i in (len(ref), len(ref)+3)
        check(page["v"] == v and page["status"] == ("invalid" if stale else "partial")
              and len(page["reply"])==64, (key,i,"回复"))
        if i < len(ref):
            check(page["reply"] == ref[i], (key,i,"共同回复"))
        before = old if old.get("v")==v else {}
        kinds = []
        n = misses = 0
        for name, count in page["counts"].items():
            src,op,scope,origin=name.split()
            check(src in list("PFUA") and origin in list("PFUA") and op in ["N","E"] and
                  scope in ["miss","same","other","old"] and type(count) is int and count>0, "计数")
            check(scope in ("old","other") or src==origin, "初次来源")
            check(scope!="old" or before, "换版继承")
            n += count
            misses += count if scope=="miss" else 0
            kinds.append(src)
        check(page["n"]==before.get("n",0)+n and page["keys"]==before.get("keys",0)+misses,
              (key,i,"票和唯一键"))
        change=0
        for k in ("turn","consumed"):
            diff=page[k]-before.get(k,0)
            check(diff>=0 and (k!="consumed" or "A" not in kinds or diff>0), (key,i,k))
            change+=diff
        check(change==(0 if stale else json.loads(q)["work"]), (key,i,"进度"))
        check(page["entries"]>=before.get("entries",0) and
              (not stale or (n==0 and page["entries"]==before["entries"])), (key,i,"初始化"))
        old=page


def report(data):
    totals = Counter()
    origins = Counter()
    groups = {}
    for row, job in zip(data,workloads(),strict=True):
        verify(row,job)
        key, _, ref = job
        for i,p in enumerate(row["pages"]):
            phase = "打开" if not i else "追加" if i < len(ref) else "补测"
            totals[phase,"批"]+=1
            totals[phase,"空票"]+=int(not p["counts"])
            for k,n in p["counts"].items():
                a,op,kind,b = k.split()
                counts=groups.setdefault((phase,a,op),Counter())
                counts[kind]+=n
                totals[phase,kind]+=n
                if kind!="miss":
                    origins[phase,b,a]+=n
    print("阶段 来源 请求种类 未中 同根 另根 旧批")
    for label,d in sorted(groups.items()):
        print(*label,*(d[k] for k in ("miss","same","other","old")))
    for phase in ("打开","追加","补测"):
        print(phase,{k:v for (p,k),v in totals.items() if p==phase},
              {b+">"+a:n for (p,b,a),n in origins.items() if p==phase})


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("--suffix",type=Path)
    ap.add_argument("--stop",type=Path)
    ap.add_argument("--until",type=datetime.fromisoformat)
    ap.add_argument("--out",type=Path,default=HERE/"pages.jsonl")
    args=ap.parse_args()
    paths.provenance()
    if args.suffix:
        check(args.until and args.until.tzinfo and args.stop and
              "version 4.19.0," in sp.check_output(["lean","--version"]).decode(), "缺少限制或版本")
        guard(args)
        with TemporaryDirectory(dir=HERE) as folder:
            tmp=Path(folder)
            # 只切换本进程内编译函数读取的验收源，输入计划与源码摘要仍由原模块核对。
            compare.HERE=HERE
            probe=compare.compile_probe("suffix",args.suffix,tmp/"suffix")
            with args.out.open("xb") as out:
                for row,job in zip(pages(probe,args,tmp),workloads(),strict=True):
                    verify(row,job)
                    out.write((json.dumps(row,sort_keys=True,separators=(",",":"))+"\n").encode())
                    out.flush()
    report(map(json.loads,args.out.read_bytes().splitlines()))


if __name__=="__main__":
    main()
