"""四组断言对照。每次独立调用 jointBench，另由发布版 forward 穷举封闭域。"""
from __future__ import annotations

import argparse
from copy import deepcopy
import ctypes
from ctypes.wintypes import DWORD, HANDLE
import json
from pathlib import Path
from subprocess import PIPE, Popen
from time import perf_counter_ns

from clean import check_source, sha
from fixtures.forward_fixtures import (config, forward, observe, opening, slice_views, two_days)
from protocol import FIXTURES, HERE, LEAN, canonical, check_key, digest, request


class Memory(ctypes.Structure):
    _fields_ = [("cb", DWORD), ("faults", DWORD), ("peak", ctypes.c_size_t),
                ("rest", ctypes.c_size_t * 7)]


def timed(exe, switch, task):
    memory = ctypes.WinDLL("psapi", use_last_error=True).GetProcessMemoryInfo
    memory.argtypes = HANDLE, ctypes.POINTER(Memory), DWORD
    wire = (json.dumps(task, ensure_ascii=False, separators=(",", ":")) + "\n").encode()
    start = perf_counter_ns()
    with Popen([exe, switch], stdin=PIPE, stdout=PIPE) as p:
        out, _ = p.communicate(wire)
        wall = perf_counter_ns() - start
        assert p.returncode == 0
        m = Memory()
        m.cb = ctypes.sizeof(m)
        if not memory(HANDLE(int(p._handle)), ctypes.byref(m), m.cb):
            raise ctypes.WinError(ctypes.get_last_error())
        assert m.peak > 0
    report = json.loads(out)
    report.update(peakWorkingSetBytes=m.peak, wallNanos=wall)
    return report


def key(c):
    """只编码当前四个样本共用的制作子域。开放域另见 protocol.check_key。"""
    assert c["extra"] == {} and all(not row["sources"] for row in c["roster"])

    def pack(rows):
        return "".join(f"{len(x)}:{x}" for x in rows)

    def atom(x):
        if x is None:
            return "_"
        return ("s" if type(x) is str else "n") + str(x)

    def fields(obj, names):
        return pack(atom(obj.get(name)) for name in names.split())

    people = [pack([fields(p, "name origin"), fields(p["role"], "front back"), ""])
              for p in c["roster"]]
    dates = [fields(e, "day title note event actor") for e in c["calendar"]]
    result = pack([fields(c, "m seats talk special loops days d y"), pack(map(atom, c["x"])),
                   pack(["_"] * 9), pack(sorted(dates)), pack(sorted(people))])
    check_key(result, c)
    return result


def views(t, n):
    return slice_views(t["views"], t["cuts"][n-1])


def all_labels(exe, task):
    """仅用正式 enabled 和 step，记录给定根后每一层，不因目标命中提前退出。"""
    expected, widths = set(), [0] * (task["depth"] + 1)
    target = list(map(canonical, task["request"]["views"]))
    for c in task["configs"]:
        with forward(exe) as send:
            h = send("initialize", config=c)["id"]
            level = [send("replay", id=h, labels=path)["id"] for path in task["paths"]]
            for d in range(task["depth"]+1):
                widths[d] += len(level)
                children = []
                for u in level:
                    if list(map(canonical, observe(send, u))) == target:
                        expected.add(key(c))
                    if d < task["depth"]:
                        for label in send("enabled", id=u)["labels"]:
                            children.append(send("step", id=u, label=label)["id"])
                level = children
    return expected, {"分层前缀数": widths}


def domain_keys(rows):
    return {key(config(row[1:])) for row in rows}


def cases(exe, traces):
    same, spent, cross, alternate = (traces[t] for t in ("same", "spent", "cross", "alternate"))
    cfg, path = same["config"], same["labels"]
    first = opening(exe, same, alternate)["keys"]["same"]["joint"]
    for locked in (True, False):
        task = dict(test="slots", request=request(views(same, 4), "joint"), config=cfg, locked=locked)
        rows = [row for row in first if not locked or row[1] == "主谋"]
        yield ("首槽锁定" if locked else "首槽自由"), task, domain_keys(rows), {"全排列数": len(first)}

    source = dict(test="sources", request=request(same["views"], "joint"), configs=[cfg],
                  paths=[path[:90], spent["labels"]], depth=2)
    control = dict(source, request=request(views(same, 38), "joint"), paths=[path[:37]], depth=1)
    for name, task in (("第二日放密", source), ("结束声明", control)):
        yield name, task, *all_labels(exe, task)

    configs = []
    for p in cfg["roster"]:
        c = deepcopy(cfg)
        c["calendar"][0]["actor"] = p["name"]
        configs.append(c)
    with forward(exe) as send:
        h = send("initialize", config=configs[1])["id"]
        missing = observe(send, send("replay", id=h, labels=path[:44])["id"])
        assert missing[0]["messages"][-1] == ["事件", ["失踪", "未发生"]]
    for name, target in (("失踪未发生", missing), ("失踪发生", views(same, 46))):
        task = dict(test="events", request=request(target, "joint"), configs=configs,
                    paths=[path[:43]], depth=3)
        yield name, task, *all_labels(exe, task)

    two = two_days(exe, same, spent)
    assert two["before"]["keys"] == first
    repeated = spent["labels"] + path[90:]
    task = dict(test="backflow", request=request(same["views"], "joint"), config=cfg,
                old=request(spent["views"], "joint"), paths=[path, repeated], cut=90, fixed=False)
    yield "同轮追加", task, domain_keys(two["after"]["keys"]), {"旧键数": len(first), "指定路径数": 2}

    c, path = cross["config"], cross["labels"]
    with forward(exe) as send:
        h = send("initialize", config=c)["id"]
        for n in (76, len(path)):
            end = send("replay", id=h, labels=path[:n])["id"]
            grouped = send("observeGrouped", id=end, audience="joint", authorized=True)
            assert grouped["views"] == views(cross, n)
            assert grouped["choiceGroups"] == [[1, 0, 0], [0, 1, 0]][:1 if n == 76 else 2]
    current = dict(request(cross["views"], "joint"), choiceGroups=grouped["choiceGroups"])
    task = dict(test="backflow", request=current, config=c,
                old=request(views(cross, 76), "joint"), paths=[path], cut=76, fixed=True)
    yield "跨轮追加", task, {key(c)}, {"旧键数": 1, "指定路径数": 1}


def measure(native, name, task, expected, evidence):
    metric = {"slots": "assignments", "sources": "sequences", "events": "effectActors",
              "backflow": "repeated"}[task["test"]]
    result = {"输入": digest(task), "独立复算": evidence, "键": sorted(expected), "指标": metric}
    assert expected
    for flag in ("off", "on"):
        row = timed(native, flag, task)
        actual = set()
        for hit in row.pop("results"):
            k, c = hit["key"], hit["candidate"]
            assert key(c) == k and k not in actual
            actual.add(k)
        assert actual == expected, (name, flag, len(actual), len(expected))
        row["实测值"] = row["edges"][metric] if metric == "sequences" else row[metric]
        result[flag] = row
        print(name, flag, len(actual), metric, row["实测值"], row["edges"], flush=True)
    before, after = result["off"]["实测值"], result["on"]["实测值"]
    if name in ("首槽锁定", "第二日放密", "失踪未发生", "同轮追加"):
        assert after < before
    else:
        assert after == before
    return result


def run(native, oracle, candidate=False):
    names = ("same", "spent", "cross", "alternate")
    traces = {name: json.loads((FIXTURES / (name + ".json")).read_bytes()) for name in names}
    release = check_source(candidate)
    assert sha(oracle) == release["程序"]["forward"]
    files = [Path(__file__), HERE / "protocol.py", HERE / "clean.py",
             FIXTURES / "forward_fixtures.py", HERE / "JointBench.lean"]
    record = {"正向": sha(oracle), "对照入口": sha(native),
              "样本": {n: digest(t) for n, t in traces.items()},
              "检查脚本": {p.relative_to(LEAN).as_posix(): sha(p) for p in files}}
    reasons = {}
    for name, t in traces.items():
        req = request(t["views"], "joint")
        if name == "cross":
            with forward(oracle) as send:
                h = send("initialize", config=t["config"])["id"]
                end = send("replay", id=h, labels=t["labels"])["id"]
                grouped = send("observeGrouped", id=end, audience="joint", authorized=True)
                assert grouped["views"] == t["views"]
                req["choiceGroups"] = grouped["choiceGroups"]
        report = timed(native, "reasons", req)
        people = {p["name"] for p in t["config"]["roster"]}
        assert set(report["supported"]) == ({"大小姐"} if name == "same" else people)
        reasons[name] = {k: report[k] for k in ("gains", "domain", "trail", "supported")}
    assert [g["cycle"] for g in reasons["cross"]["gains"]] == ["1", "2"]
    assert not reasons["alternate"]["gains"]
    record["传播理由"] = reasons
    record["对照"] = {name: measure(native, name, task, expected, ev)
                       for name, task, expected, ev in cases(oracle, traces)}
    assert sha(native) == record["对照入口"]
    assert all(sha(LEAN / n) == h for n, h in record["检查脚本"].items())
    return record


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("验收须开启断言")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--native", type=Path, default=LEAN / ".lake/build/bin/jointBench.exe")
    parser.add_argument("--forward", type=Path, default=LEAN / ".lake/build/bin/forward.exe")
    parser.add_argument("--record", action="store_true", help="保存全部通过的测量")
    parser.add_argument("--candidate", action="store_true", help="仅对照本轮源码，另存记录")
    opt = parser.parse_args()
    record = run(opt.native.resolve(), opt.forward.resolve(), opt.candidate)
    if opt.record:
        (HERE / ("history-bench.json" if opt.candidate else "bench.json")).write_text(json.dumps(record, ensure_ascii=False, indent=2) + "\n",
                                         encoding="utf8", newline="\n")
    print("四项单开关与退化样本全部通过")
