"""按编号和批次取共同完成前缀。用已核记录，绝不外推被截断的页。"""
import csv
import io
import json
import sys
from collections import Counter
from statistics import median

from report import HERE, b, check, complete, main as validate


def read(folder):
    validate(folder)
    path = HERE / folder
    rows = [json.loads(line) for line in (path / "raw.jsonl").read_bytes().splitlines()]
    check(len(rows) == 76, "需要 36 对随机请求和两组受控配对")
    return path, [[r for r in rows if r["program"] == side] for side in ("original", "new")]


def compare(folder):
    path, (original, new) = read(folder)
    table = io.StringIO()
    out = csv.writer(table, delimiter="\t", lineterminator="\n")
    labels = ["首批", "后续提示", "结构", "原串", "批间与起始"]
    out.writerow(["编号", "先测", "共同页", "原至末页毫秒", "新至末页毫秒", "新减原毫秒"] +
                 [col + side + "毫秒" for col in labels for side in ("原", "新")])
    ms = lambda ns: f"{ns / 1_000_000:.4f}"
    totals = [[0, 0] for _ in labels]
    wins, ratios, pages = Counter(), [], 0
    for i, (o, n) in enumerate(zip(original[:36], new[:36], strict=True)):
        count = min(o["returned"], n["returned"])
        first = "新" if i % 2 else "原"
        if not count:
            out.writerow([o["id"], first, 0] + [""] * (3 + 2 * len(labels)))
            continue
        sums = [[0, 0] for _ in labels]
        for k in range(count):
            a, z = o["trace"][k], n["trace"][k]
            check(complete(a) and complete(z) and
                  all(a[t] == z[t] for t in ("page", "batch", "request", "response", "size", "count")),
                  f"{o['id']} 第 {k+1} 批不一致")
            for side, t in enumerate((a, z)):
                sums[0 if not k else 1 + k % 3][side] += t["end"] - t["begin"]
        elapsed = [r["trace"][count-1]["end"] for r in (o, n)]
        for side, ns in enumerate(elapsed):
            gap = ns - sum(pair[side] for pair in sums[:-1])
            check(gap >= 0, "批次时间重叠")
            sums[-1][side] = gap
            for j, pair in enumerate(sums):
                totals[j][side] += pair[side]
        delta = elapsed[1] - elapsed[0]
        wins["快" if delta < 0 else "慢" if delta > 0 else "相同"] += 1
        ratios.append(elapsed[1] / elapsed[0])
        pages += count
        out.writerow([o["id"], first, count, *map(ms, elapsed), ms(delta)] +
                     [ms(t) for pair in sums for t in pair])
    check(bool(ratios), "无共同前缀")
    print("可比编号", len(ratios), "共同页", pages, dict(wins), "新/原中位数", round(median(ratios), 5))
    for label, pair in zip(labels, totals, strict=True):
        print(label, *map(ms, pair))
    print("共同工作量合计毫秒", *(ms(sum(xs)) for xs in zip(*totals)))
    for side, rows in (("原", original), ("新", new)):
        print(side, "随机峰值", max(r["peak_bytes"] for r in rows[:36]),
              "c0 毫秒", ms(rows[-2]["ns"]), "追加毫秒", rows[-1]["trace"][-1]["ms"],
              "追加进程峰值", rows[-1]["peak_bytes"])
    dest = path / "common.tsv"
    data = table.getvalue().encode()
    if "--write" in sys.argv and not dest.exists():
        with dest.open("xb") as f:
            f.write(data)
    check(dest.read_bytes() == data, "前缀记录不一致")


if __name__ == "__main__":
    compare(sys.argv[1] if len(sys.argv) > 1 else "paired")
