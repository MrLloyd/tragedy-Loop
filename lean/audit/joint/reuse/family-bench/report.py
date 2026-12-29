"""只读复核，写表须显式要求，已存在的表必须相同。"""
import csv
import io
import json
import sys
from collections import Counter
from itertools import zip_longest
from math import isqrt

from bench import HERE, MORE, NEW, b, check, controls, latency, reference, sha


def complete(t):
    return t.get("end", b.LIMIT) < b.LIMIT


def verify(r, src, q):
    ts = r["trace"]
    check(src.items() <= r.items() and r["query_sha"] == sha(q) and r["peak_bytes"] > 0
          and r["exit_delay_ns"] >= 0 and r["kill_ns"] >= r["ns"], src["id"])
    hit = r["result"] == "命中"
    check(hit or r["result"] == "超时", r["id"])
    prev = 0
    for i, t in enumerate(ts):
        last = i == len(ts)-1
        check(t["batch"] == i+1 and t["page"] == b.PAGES[i%3]+str(i//3)
              and t["request"] == sha(MORE if i else q)
              and prev <= t["begin"] < b.LIMIT and t["begin"] <= t["received"], r["id"])
        if complete(t):
            prev = t["end"]
            check(t["received"] <= prev and latency.digest(t["response"]) and t["size"] > 0
                  and (t["count"] > 0) == (last and hit), r["id"])
        else:
            check(last and not hit and t.get("end", t["received"]) >= b.LIMIT, r["id"])
    if hit:
        check(sha(r["first"].encode()) == r["first_sha"] and complete(ts[-1]), r["id"])
    derived = dict(trace=ts, result=r["result"])
    b.summarize(derived)
    check(derived.items() <= r.items(), r["id"])


def band(r):
    return "截止未中" if r["result"] == "超时" else "一秒内" if r["ns"] <= 10**9 else "一至五秒"


def fields(r):
    return [band(r), r["ns"]/1e6, r["peak_bytes"], r["returned"], r.get("at_1s","已中"),
            r.get("at_5s","已中"), r["longest"], r.get("first_sha","-"),
            r["returned"] if "first_sha" in r else "-"]


def compare(rows, base, table):
    labels = "档 毫秒 峰值字节 完成页 一秒位 五秒位 最慢页 首键SHA256 首批号".split()
    cases = [["编号","模组","授权","阶段"]+[side+x for side in ("原","新") for x in labels]
             +["共同页","失配批号","首键与批号","新减原毫秒","变化","推导正层完成页"]]
    pages = [["编号","批号","页","原请求","新请求","原完整回复","新完整回复","核查"]]
    errors = 0
    for r, o in zip(rows, base, strict=True):
        check(r["id"] == o["id"] and r["hello_sha"] == o["hello_sha"], r["id"])
        common, bad, positive = 0, [], 0
        for i, (a, z) in enumerate(zip_longest(o["trace"], r["trace"], fillvalue={})):
            same = all(a.get(k) == z.get(k) for k in ("request","response"))
            both = complete(a) and complete(z)
            common += both
            if both and not same:
                bad.append(i+1)
            if complete(z) and i%3 == 1:
                n = i//3
                d = (isqrt(8*n+1)-1)//2
                positive += n < d*(d+3)//2
            pages.append([r["id"], i+1, (a or z)["page"], a.get("request"), z.get("request"),
                          a.get("response"), z.get("response"),
                          ("相同" if same else "失配") if both else
                          "仅原完成" if complete(a) else "仅新完成" if complete(z) else "均未完成"])
        keys = "不可比"
        if "first_sha" in r and "first_sha" in o:
            keys = "相同" if fields(r)[-2:] == fields(o)[-2:] else "失配"
        errors += len(bad) + (keys == "失配")
        delta = (r["ns"]-o["ns"])/1e6
        change = ("均截止" if r["result"] == o["result"] == "超时" else
                  "新增命中" if o["result"] == "超时" else "退至截止" if r["result"] == "超时" else
                  "变慢" if delta > 0 else "变快" if delta < 0 else "持平")
        cases.append([r[k] for k in ("id","module","audience","phase")] + fields(o)+fields(r)
                     + [common, str(bad), keys, delta, change, positive])
    table("cases", cases)
    table("pages", pages)
    print(Counter(map(band,rows)),Counter(x[-2] for x in cases[1:]),
          "共同页、推导正层、失配",sum(x[-6] for x in cases[1:]),sum(x[-1] for x in cases[1:]),errors)
    return errors


def main(folder):
    check(folder in ("records","rerun","paired"), "目录")
    path = HERE/folder
    env = json.loads((path/"env.json").read_bytes())
    check(env["solver"] == NEW and env["script"] == sha((HERE/"bench.py").read_bytes())
          and all(sha((b.HERE/p).read_bytes()) == h for p,h in env["inputs"].items()), "锁")
    raw = list(map(json.loads,(path/"raw.jsonl").read_bytes().splitlines()))
    base = latency.load("baseline")
    names = ["original","new"] if len(raw)==76 else ["new"]
    check([r["program"] for r in raw] == [x for i in range(38) for x in names[::(-1 if i%2 else 1)]], "顺序")
    errors = 0
    for name in names:
        def table(label, data):
            f = path/f"{name}-{label}.tsv"
            buf = io.StringIO()
            csv.writer(buf, delimiter="\t", lineterminator="\n").writerows(data)
            data = buf.getvalue().encode()
            if not f.exists() and "--write" in sys.argv:
                f.write_bytes(data)
            check(f.read_bytes() == data, f.name)

        rows = [r for r in raw if r["program"] == name]
        check(all(r["exe"] == (NEW if name=="new" else b.SOLVER) for r in rows), "摘要")
        for (src,q), r in zip(b.inputs(), rows[:36], strict=True):
            verify(r,src,q)
        errors += compare(rows[:36],base,table)
        if name=="new" and len(names)==2:
            errors += compare(rows[:36], raw_original, lambda label,data:table("paired-"+label,data))
        raw_original = rows[:36]
        ctl = [["组","批","操作","请求","参考回复","实测回复","相同","参考毫秒","实测毫秒","峰值字节"]]
        for i,(r,qs,ref) in enumerate(zip(rows[36:],controls(),reference(),strict=True)):
            check(r["id"] == f"c{i}" and r["result"]=="完成", "受控未完成")
            prev = 0
            for t,q,line,ms in zip(r["trace"],qs,ref["lines"],ref["ms"],strict=True):
                eq = sha(line.encode()) == t["response"]
                check(eq == t["equal"] and sha(q) == t["request"], "受控数据")
                errors += not eq
                ctl.append([r["id"],t["batch"],t["page"],sha(q),sha(line.encode()),t["response"],
                            eq,round(ms-prev,4),t["ms"],r["peak_bytes"]])
                prev = ms
        table("control",ctl)
    check(not errors,"存在失配")


if __name__ == "__main__":
    main(sys.argv[1] if len(sys.argv)>1 else "records")
