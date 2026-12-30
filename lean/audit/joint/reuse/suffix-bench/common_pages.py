"""复算三方共同页及固定输入，不把超时后的在途页加入分母。"""
from collections import Counter
import json
from pathlib import Path
from statistics import median
import sys

from compare_builds import HERE, three, provenance


def compare(out):
    three.provenance = provenance
    three.report(out)
    groups = {}
    for row in map(json.loads, (out / "raw.jsonl").read_bytes().splitlines()):
        groups.setdefault(row["id"], {})[row["program"]] = row
    kinds = three.NAMES
    table = [["编号", "共同页", "三方同中", *[n+"毫秒" for n in kinds],
              *[n+"完成页" for n in kinds], *[n+"最慢页" for n in kinds]]]
    by_case = {}
    totals = {n: Counter() for n in kinds}
    for case, g in groups.items():
        if case.startswith("c"):
            continue
        records = [g[n] for n in kinds]
        k = min(r["returned"] for r in records)
        hit = all("first_sha" in r for r in records)
        for i in range(k):
            ts = [r["trace"][i] for r in records]
            three.check(all(three.complete(t) for t in ts)
                        and len({(t["batch"], t["page"], t["request"], t["response"],
                                  t["size"], t["count"]) for t in ts}) == 1, case)
        times = {}
        for r in records:
            name = r["program"]
            t = totals[name]
            t["页"] += r["returned"]
            t[three.band(r)] += 1
            t["峰"] = max(t["峰"], r["peak_bytes"])
            if not k:
                continue
            ticks = r["trace"][:k]
            elapsed = times[name] = ticks[-1]["end"]
            for i, tick in enumerate(ticks):
                key = ("提示", "结构", "原串")[i % 3] if i else "首批"
                cost = tick["end"] - tick["begin"]
                t[key] += cost
                elapsed -= cost
            three.check(elapsed >= 0, case)
            t["间隔"] += elapsed
            t["累计"] += times[name]
        if k:
            by_case[case] = times
        table.append([case, k, int(hit), *[f"{times[n]/1e6:.4f}" if k else "" for n in kinds],
                      *[r["returned"] for r in records], *[r["longest"] for r in records]])
    three.check(len(table) == 37, "用例")
    print("三方共同用例、页、同中", len(by_case), sum(r[1] for r in table[1:]),
          sum(r[2] for r in table[1:]))
    for n in kinds:
        print(n, dict(totals[n]), "未中",
              [c for c, g in groups.items() if g[n]["result"] == "超时"])
        vals = [g[n] for c, g in groups.items() if c.startswith("c1")]
        print("c1 追加墙钟秒、CPU秒、工作集峰值字节",
              [((t["received"] - t["begin"])/1e9, t["cpu"]/1e9, r["peak_bytes"])
               for r in vals for t in r["trace"][-1:]])
    for n in kinds[:-1]:
        gaps = [(v["suffix"] - v[n], c) for c, v in by_case.items()]
        print("suffix 相对", n, "中位比", median(v["suffix"]/v[n] for v in by_case.values()),
              "快", sum(t < 0 for t, _ in gaps), "慢", sum(t > 0 for t, _ in gaps),
              "最大退化纳秒", max(gaps), "最大节省纳秒", min(gaps))
    three.save(out, "common.tsv", table)


if __name__ == "__main__":
    compare(Path(sys.argv[1]) if len(sys.argv) > 1 else HERE / "paired")
