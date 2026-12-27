"""不同身份配置、同一已有公开历史。未经正向制作、重放、单席核对的配置不参加计时。"""
from copy import deepcopy
from itertools import combinations
import argparse
import csv
import sys

from common import session, load, view, keys
from fixtures import cases
from performance import timed


def variants(f, base, limit=4):
    reference = view(f, base, length=base["cut"])
    found = [base]
    names = ["原始"]
    for i, j in combinations(range(len(base["config"]["roster"])), 2):
        alt = deepcopy(base)
        left, right = (alt["config"]["roster"][k] for k in (i, j))
        if left["role"] == right["role"]:
            continue
        for key in ("role", "sources"):
            left[key], right[key] = right[key], left[key]
        init = f("initialize", config=alt["config"])
        if "error" in init:
            continue
        prefix = f("replay", id=init["ok"]["id"], labels=alt["labels"][:alt["cut"]])
        if "error" in prefix:
            continue
        if f("observe", seat="0", id=prefix["ok"]["id"])["ok"] != reference:
            continue
        found.append(alt)
        names.append(left["name"] + "↔" + right["name"])
        if len(found) == limit:
            break
    assert len(found) > 1, base["name"]
    return found, "、".join(names)


def main(repeat, report):
    output = csv.writer(report, lineterminator="\n")
    output.writerow(["配置", "窗口", "候选", "数量", "命中键数", "原增量毫秒", "新入口毫秒",
                     "原耗时除新耗时", "建议命中", "整段肯定复用", "整段否定复用", "子式复用", "末步排除"])
    with session("forward") as f, session("historyBench") as bench:
        for x in cases()[:18]:
            module, window = x["name"].split("-")
            if window == "card":
                x["cut"] -= 1
            target = view(f, x)
            group, names = variants(f, x)
            load(bench, group)
            n = len(keys(bench("original", history=target)))
            assert 1 <= n <= len(group)
            vals = timed(bench, target, n, repeat)
            output.writerow([module, window, names, len(group), n, *vals])
            report.flush()
            print(module, window, n, "/", len(group), vals[2], file=sys.stderr, flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--repeat", type=int, default=3)
    parser.add_argument("--out", type=argparse.FileType("w", encoding="utf-8"), default=sys.stdout)
    args = parser.parse_args()
    main(args.repeat, args.out)
