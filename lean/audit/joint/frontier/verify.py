"""只读核对本次候选证据。既不改写正式记录，也不替代 release.py。"""
from collections import Counter
import json
from pathlib import Path
import sys
import trace
import trace_gain

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from clean import LEAN, RELEASE, sha

def read(name):
    return json.loads((HERE / (name + ".json")).read_bytes())

def files(root, table):
    for name, digest in table.items():
        assert sha(root / name) == digest, name

def main():
    if not __debug__:
        raise RuntimeError("验收须开启断言")
    exe = sha(trace.EXE)
    p, t, gain, protocol, depth = map(read, ["proofs", "trace", "trace_gain", "protocol", "depth"])
    assert exe == p["入口"] == protocol["程序"] == t["exe"] == gain["exe"]
    files(LEAN, p["相关文件"])
    files(HERE.parent, protocol["检查文件"])
    assert {x.relative_to(LEAN).as_posix() for x in (LEAN / "Protagonist").rglob("*.lean")} <= p["相关文件"].keys()
    roots = p["传递公理"]
    assert {"Joint.FrontierEntry.requests_once", "Joint.per_history", "Audit.Frontier.opened",
            "Audit.Frontier.partition", "Joint.Frontier.Good.complete"} <= roots.keys()
    assert all(set(v) <= {"propext", "Quot.sound", "Classical.choice"} for v in roots.values())
    assert t["objectManifest"] == gain["objectManifest"] == trace.sha(trace.wire(trace.lock()))
    assert t["instrumentedSources"] == gain["instrumentedSources"]
    paths = {x.name: x for x in [trace.FIXTURE, trace_gain.SAME, trace.EXE, trace.EXE.with_suffix(".exe.rsp")]}
    for table in [depth["文件"], t["files"], gain["files"]]:
        for name, digest in table.items():
            assert sha(paths.get(name, HERE / name)) == digest, name
    assert [len(x["keys"]) for x in protocol["逐次"]] == [1, 1, 0]
    seats = ["0", "1", "2", "joint"]
    jobs = dict(trace.examples())
    assert len(jobs) == len(t["cases"]) == 36 and len(gain["cases"]) == 4
    assert jobs.keys() == {x["case"] for x in t["cases"]}
    assert {"FS/K-F/" + s for s in seats} == {x["case"] for x in gain["cases"]}
    totals = Counter()
    for case in t["cases"] + gain["cases"]:
        name = case["case"]
        if name in jobs:
            data = jobs[name]
        else:
            data = trace_gain.requests(name.split("/")[-1])
            assert case["keyCounts"] == [1, 0, 1]
        assert trace.sha(data) == case["input"], name
        assert len(case["rows"]) == len(data.splitlines())
        for row, line in zip(case["rows"], data.splitlines()):
            assert not trace.violations(row), name
            request = json.loads(line)
            assert (row["op"], row["work"]) == (request["op"], request["work"])
            totals[row["op"]] += 1
    assert totals == Counter(open=40, append=112, more=76)
    for fault, marker in [("repeat", "duplicateEdge"), ("reset", "reset"),
                          ("drop", "lostBranch"), ("unknown", "cutErrors")]:
        m = t["mutations"][fault]
        assert m["sameReplies"] and marker in trace.violations(m["observed"])
    cuts = [json.loads(line) for line in (HERE / "cuts.jsonl").read_bytes().splitlines()]
    normal = [r for r in cuts if r[0] not in ("银弹跨边", "三席错位")]
    assert len(normal) == 468
    for _, _, _, n, _, rows in normal:
        assert len(rows) == 4
        for _, _, positions, selected in rows:
            assert n in positions and selected == [2, max(positions)]
    print(len(roots), "个声明，四项负测、整步与调用记录通过", dict(totals))
    isolated = read("isolated")
    baseline = json.loads(RELEASE.read_bytes())
    assert exe == isolated["联合入口"]
    assert sha(RELEASE) == isolated["正向发布清单"]
    assert sha(LEAN / ".lake/build/bin/forward.exe") == isolated["正向程序"] == baseline["程序"]["forward"]
    for key in ("联合源码", "故障测试输入", "历史输入"):
        files(LEAN, isolated[key])
    for name, digest in isolated["验收脚本"].items():
        assert sha((HERE if name == "isolated.py" else HERE.parent) / name) == digest
    assert set(isolated["实际构建模块"]) <= baseline["源码"].keys() | isolated["联合源码"].keys()
    for case in jobs:
        assert isolated["协议"][case]["重放候选数"] > 0
    assert isolated["独立历史差分"] == (HERE / "history.txt").read_text("utf8").splitlines()
    print("候选证据一致", exe)

if __name__ == "__main__":
    main()
