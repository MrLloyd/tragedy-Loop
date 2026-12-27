"""对照同一二进制内的原增量递归与新入口。按配置分别输出，含未加速的情况。"""
from copy import deepcopy
from statistics import median
from time import perf_counter_ns
import argparse
import csv
import sys

from common import session, load, view, keys
from fixtures import cases


def candidates(case, n):
    for i in range(n):
        c = deepcopy(case)
        c["config"]["title"] += "·候选" + str(i)
        if case["name"].endswith("-card"):
            c["cut"] -= 1  # G6.增加和提交各一条
            if i >= 2:
                c["config"]["calendar"][0]["secret"] += "·另一个假设"
        yield c


def timed(bench, history, n, repeat):
    samples = {"original": [], "optimized": []}
    stats = None
    ref = None
    for k in range(repeat + 1):
        order = list(samples)
        if k % 2:
            order.reverse()
        for op in order:
            start = perf_counter_ns()
            r = bench(op, history=history)
            elapsed = (perf_counter_ns() - start) / 1_000_000
            if k:
                samples[op].append(elapsed)
            actual = keys(r)
            assert len(actual) == n, (n, len(actual))
            if ref is None:
                ref = actual
            assert ref == actual
            if op == "optimized":
                stats = r["stats"]
    old, new = (median(t) for t in samples.values())
    return [round(old, 3), round(new, 3), round(old / new, 2),
            *(stats[k] for k in ("guided", "sharedHit", "sharedMiss", "expressions", "excluded"))]


def main(repeat, report):
    output = csv.writer(report, lineterminator="\n")
    output.writerow(["配置", "窗口", "个数", "步数", "目标", "原增量毫秒", "新入口毫秒",
                     "原耗时除新耗时", "建议命中", "整段肯定复用", "整段否定复用", "子式复用", "末步排除"])
    with session("forward") as forward, session("historyBench") as bench:
        for case in cases()[:18]:
            m, window = case["name"].split("-")
            h = view(forward, case)
            bad = deepcopy(h)
            bad["messages"][-1][1][-2] = "99"
            title = "行动增加" if window == "card" else "五任意"
            for n in (1, 4):
                load(bench, list(candidates(case, n)))
                for label, target, size in (("命中", h, n), ("不匹配", bad, 0)):
                    vals = timed(bench, target, size, repeat)
                    if n == 4 and label == "命中" and window == "card":
                        assert vals[4] >= 2 and vals[6] >= 1, (m, vals)
                    if n == 4 and label == "不匹配":
                        assert vals[5] > 0 and (window == "card" or vals[-1] > 0), (m, vals)
                    output.writerow([m, title, n, 2, label, *vals])
                    report.flush()
            print(m, window, "通过", file=sys.stderr, flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--repeat", type=int, default=3)
    parser.add_argument("--out", type=argparse.FileType("w", encoding="utf-8"), default=sys.stdout)
    args = parser.parse_args()
    main(args.repeat, args.out)
