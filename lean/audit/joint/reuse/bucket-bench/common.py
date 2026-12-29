"""从交错复测的原始记录复算三方同时完成的前缀。"""
import json
from collections import Counter
from pathlib import Path
from statistics import median
import sys

from three import NAMES, band, check, complete, report, save

def compare(out):
    report(out)
    data = list(map(json.loads, (out / "raw.jsonl").read_bytes().splitlines()))
    cases = {}
    for row in data:
        if not row["id"].startswith("c"):
            cases.setdefault(row["id"], {})[row["program"]] = row
    table = [["编号", "共同页", "同中", *[f"{n}毫秒" for n in NAMES],
              *[f"{n}最慢页" for n in NAMES], *[f"{n}五秒位" for n in NAMES]]]
    totals = {n:[0]*5 for n in NAMES}
    elapsed = {}
    counts = {n:Counter() for n in NAMES}
    pages = hits = 0
    for id_, case in cases.items():
        rs = [case[n] for n in NAMES]
        k = min(r["returned"] for r in rs)
        check(k > 0, id_)
        pages += k
        hit = all("first_sha" in r for r in rs)
        hits += hit
        for i in range(k):
            ts = [r["trace"][i] for r in rs]
            check(all(complete(t) for t in ts) and len({(t["batch"],t["page"],t["request"],
                  t["response"],t["size"],t["count"]) for t in ts}) == 1, id_)
        times = []
        for r in rs:
            part = totals[r["program"]]
            ts = r["trace"][:k]
            end = ts[-1]["end"]
            times.append(end)
            part[4] += end
            for i,t in enumerate(ts):
                spent = t["end"]-t["begin"]
                part[0 if not i else 1+i%3] += spent
                part[4] -= spent
            counts[r["program"]].update([band(r)])
        elapsed[id_] = times
        table.append([id_, k, int(hit), *[f"{t/1e6:.4f}" for t in times],
                      *[r["longest"] for r in rs],
                      *[r.get("at_5s","已中") for r in rs]])
    print("三方", len(cases), pages, hits)
    for i,n in enumerate(NAMES):
        rs = [v[n] for v in cases.values()]
        print(n, counts[n], sum(r["returned"] for r in rs), max(r["peak_bytes"] for r in rs),
              [round(t/1e9,5) for t in totals[n]],sum(totals[n])/1e9,
              "未中", [r["id"] for r in rs if r["result"] == "超时"])
        if i != 2:
            gap = [(v[2]-v[i], k) for k,v in elapsed.items()]
            print("bucket 相对",n,"中位比",median(v[2]/v[i] for v in elapsed.values()),
                  "快",sum(t<0 for t,_ in gap), "慢",sum(t>0 for t,_ in gap),
                  "最大退化", max(gap))
        print("c1 追加墙钟和 CPU 秒",[(r["id"],(r["trace"][-1]["received"]-r["trace"][-1]["begin"])/1e9,
              r["trace"][-1]["cpu"]/1e9) for r in data if r["program"] == n and r["id"].startswith("c1")])
    save(out, "common.tsv",table)


if __name__ == "__main__":
    compare(Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).resolve().parent/"paired")
