"""离线核查采集记录，输出逐条三档对照。"""
import json
import re
import sys
from collections import Counter

from baseline import HERE, LIMIT, PAGES, SOLVER, FORWARD, FILES, check, inputs, sha, wire, summarize


def digest(s):
    return isinstance(s, str) and re.fullmatch("[0-9a-f]{64}", s)


def load(name):
    check(re.fullmatch(r"(baseline|latency)[A-Za-z0-9_-]*", name), "文件名")
    data = (HERE / (name + ".jsonl")).read_bytes()
    rows = list(map(json.loads, data.splitlines()))
    check(len(rows) == 36, "未收齐 36 条")
    env = rows[0]["env"]
    check(env["forward"] == FORWARD and env["work"] == 1 and env["deadline_ns"] == LIMIT
          and env["files"] == list(map(list, FILES)) and digest(env["solver"]), "环境不符")
    if name == "baseline":
        check(env["solver"] == SOLVER and sha(data) == "0816dcd89ade5353f97a73f6832391a63bb967dca7f9aec89e876fe24e1a5680", "原链记录不符")
        check(env["script"] == sha((HERE / "baseline.py").read_bytes()), "采集器变动")
    more = sha(wire(dict(op="more", version=1, work=1)))
    for (src, query), r in zip(inputs(), rows, strict=True):
        why = src["id"]
        check(src.items() <= r.items() and r["env"] == env and r["query_sha"] == sha(query)
              and r["hello_request"] == sha(b"{}\n") and digest(r["hello_sha"]), why)
        if r["result"] == "异常":
            raise ValueError(why + " 采集异常，请单独检查记录")
        hit = r["result"] == "命中"
        check(hit or r["result"] == "超时", why)
        ts = r["trace"]
        check(ts and r["peak_bytes"] > 0 and r["exit_delay_ns"] >= 0
              and r["kill_ns"] >= r["ns"], why)
        prev = 0
        for i, t in enumerate(ts):
            last = i == len(ts)-1
            check(t["batch"] == i+1 and t["page"] == PAGES[i%3]+str(i//3)
                  and t["request"] == (more if i else sha(query))
                  and prev <= t["begin"] < LIMIT and t["begin"] <= t["received"], why)
            if t["received"] >= LIMIT:
                check(last and not hit and (t["response"] is None or digest(t["response"])), why)
                continue
            prev = t["end"]
            check(digest(t["response"]) and t["received"] <= prev and t["count"] >= 0, why)
            if prev >= LIMIT:
                check(last and not hit, why)
            else:
                check((t["count"] > 0) == (last and hit), why)
        if hit:
            check(digest(r["first_sha"]) and r["ns"] < LIMIT, why)
        derived = dict(result=r["result"], trace=ts)
        summarize(derived)
        check(derived.items() <= r.items(), why)
    return rows


def band(result, ms):
    return "止" if result == "超时" else "快" if ms <= 1000 else "慢"


def report(rows, reference=None):
    counts, old_counts = Counter(), Counter()
    print("|编号|模组/席/阶段|原档 ms|本档 ms|变化 ms|已回|1秒/截止|最长页 ms|提示/结构/原串 ms|峰值 MiB|退出 ms|")
    print("|---|---|---:|---:|---:|---:|---|---|---|---:|---:|")
    for i, r in enumerate(rows):
        old, ms = r["old_ms"], r["ns"]/1e6
        before = band(r["old"], old)
        if reference:
            ref = reference[i]
            old = ref["ns"]/1e6
            before = band(ref["result"], old)
        now = band(r["result"], ms)
        counts[now] += 1
        old_counts[before] += 1
        if "止" in (before, now):
            delta = "均止" if before == now else "退化" if now == "止" else "转命中"
        else:
            delta = f"{ms-old:+.1f}"
        totals = "/".join(f"{r['totals_ns'][p]/1e6:.1f}" for p in PAGES)
        print(f"|{r['id']}|{r['module']}/{r['audience']}/{r['phase']}|{before} {old:.1f}|"
              f"{now} {ms:.1f}|{delta}|{r['returned']}|{r.get('at_1s','-')}/{r.get('at_5s','-')}|"
              f"{r['longest']} {r['longest_ns']/1e6:.1f}|{totals}|"
              f"{r['peak_bytes']/2**20:.1f}|{r['exit_delay_ns']/1e6:.2f}|")
    print()
    for label, counts_by_band in (("原", old_counts), ("本次", counts)):
        print(label + "快、慢、止分别为 " + "、".join(str(counts_by_band[k]) for k in "快慢止") + "。")


if __name__ == "__main__":
    base = load("baseline")
    if len(sys.argv) == 1:
        report(base)
    else:
        other = load(sys.argv[1])
        for field in ("system", "cpu", "threads", "python", "lean", "launcher", "script"):
            check(base[0]["env"][field] == other[0]["env"][field], field + " 不同")
        report(other, base)
        for a, b in zip(base, other):
            diff = [x["batch"] for x, y in zip(a["trace"], b["trace"])
                    if x.get("end", LIMIT) < LIMIT and y.get("end", LIMIT) < LIMIT
                    and x["response"] != y["response"]]
            if diff:
                print(a["id"], "首个共同已回批摘要差异", diff[0])

