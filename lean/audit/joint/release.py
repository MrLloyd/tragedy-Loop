"""核对联合入口、隔离验收和证明记录。模拟停用和进程重开，成功后才可写清单。"""
import argparse
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from clean import HERE, LEAN, RELEASE, check_source, sha
from protocol import digest as json_digest


def require(ok, problem):
    if not ok:
        raise RuntimeError(problem)


def read(name):
    return json.loads((HERE / name).read_bytes())


def validate_records(baseline, clean, proof, bench):
    """只核对记录，不签发清单。正式发布另须核对未替换的正向基准。"""
    actual = sha(LEAN / ".lake/build/bin/protagonist.exe")
    required = {"Joint.per_history", "Joint.report_iff", "Joint.universal_iff",
                "Joint.Session.key_union_iff", "Joint.Session.append_covered",
                "Joint.Session.pending_iff", "Joint.Session.eventual_hit",
                "Joint.forest_complete", "Joint.forest_fast_complete", "Joint.forest_total",
                "whole_history_iff", "different_headers"}
    roots = proof["传递公理"]
    require(required <= roots.keys() and all(set(v) <= {"propext", "Quot.sound", "Classical.choice"}
            for v in roots.values()), "缺少逐历史定理或存在未许可公理")
    sources = {p.relative_to(LEAN).as_posix() for p in (LEAN / "Protagonist").rglob("*.lean")}
    require(sources <= clean["联合源码"].keys() and sources <= proof["相关文件"].keys(),
            "联合源码未全量复核")
    require(sha(LEAN / ".lake/build/bin/jointBench.exe") == bench["对照入口"], "对照程序变化")
    require(actual == clean["联合入口"] == proof["入口"], "本机、隔离与定理审查的入口不一致")
    require(sha(RELEASE) == clean["正向发布清单"] and
            clean["正向程序"] == bench["正向"] == baseline["程序"]["forward"], "正向基准变化")
    for root, table in ((LEAN, proof["相关文件"]), (LEAN, clean["联合源码"]),
                        (LEAN, clean["故障测试输入"]), (HERE, clean["检查脚本"]),
                        (LEAN, bench["检查脚本"])):
        for name, digest in table.items():
            require(sha(root / name) == digest, f"首个不同文件 {name}")
    for name, digest in bench["样本"].items():
        require(json_digest(read(f"fixtures/{name}.json")) == digest, name)
    allowed = set(clean["联合源码"]) | set(baseline["源码"])
    deps = clean["实际构建模块"]
    require("Protagonist/Main.lean" in deps and "Protagonist/Protocol.lean" in deps
            and set(deps) <= allowed, "独立性检查失败")
    for m in ("FS", "BTX", "BTX+", "HSA", "MZ", "AHR", "WM", "MC", "LL"):
        for seat in ("0", "1", "2", "joint"):
            require(clean["协议"][f"{m}/{seat}"]["重放候选数"] > 0, f"未重放 {m} / {seat}")
    for name in ("首槽锁定", "第二日放密", "失踪未发生", "同轮追加"):
        case = bench["对照"][name]
        require(case["on"]["实测值"] < case["off"]["实测值"], f"无严格缩减 {name}")


def verify():
    baseline = check_source()
    clean = read("clean.json")
    require("仅候选验收" not in clean, "不得用候选记录放行")
    validate_records(baseline, clean, read("proofs.json"), read("bench.json"))
    actual = sha(LEAN / ".lake/build/bin/protagonist.exe")
    require(sha(LEAN / ".lake/build/bin/forward.exe") == baseline["程序"]["forward"], "正式正向异版")
    evidence = ["proofs.json", "clean.json", "bench.json", "stage-cases.txt", "example.jsonl",
                "stage-modules.tsv", "stage-nodes.tsv", "Continuation.lean", "StageCases.lean",
                "MatchingCheck.lean", "PropagationCheck.lean", "CastingCornerCheck.lean",
                "StageIndex.lean", "stage_index.py", "CastingCheck.lean", "release.py",
                "HistoryCases.lean", "HistoryMeter.lean", "ChoiceGroups.lean", "MoveOrder.lean",
                "history_protocol.py", "history_gate.py", "history-example.jsonl", "history-cases.txt",
                "history-review.md", "history-verification.md", "rule_index.py", "rule-graph.sha256",
                "rule-index.tsv", "rule_cases.py", "rule_cases.lean", "rule-results.txt",
                "rule-verification.md", "choice_order.py", "history-before.json",
                "history-after.json", "history_cost.py", "history-boundaries.md", "history-cases.md"]
    return {"启用": True, "protagonist.exe": actual, "正式正向": clean["正向程序"],
            "启动检查": sha(LEAN / "Protagonist/run_protagonist.py"),
            "验收文件": {name: sha(HERE / name) for name in evidence}}


def exercise(record):
    root = Path(tempfile.gettempdir()).resolve()
    queries = (HERE / "example.jsonl").read_bytes()
    with tempfile.TemporaryDirectory(prefix="joint-release-", dir=root) as tmp:
        work = Path(tmp).resolve()
        require(work.parent == root and work.name.startswith("joint-release-"), "临时目录错误")
        exe = work / ".lake/build/bin/protagonist.exe"
        manifest = work / "audit/joint/release.json"
        runner = work / "Protagonist/run_protagonist.py"
        runner.parent.mkdir(parents=True)
        shutil.copyfile(LEAN / "Protagonist" / runner.name, runner)
        exe.parent.mkdir(parents=True)
        manifest.parent.mkdir(parents=True)

        def launch(payload, enabled=True):
            p = subprocess.run([sys.executable, "-B", "-X", "utf8", runner], cwd=work,
                               input=payload, stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=180)
            if not enabled:
                require(p.returncode == 1 and not p.stdout and "停用" in p.stderr.decode(), "启动未停用")
                return
            require(p.returncode == 0, p.stderr)
            return [json.loads(x) for x in p.stdout.splitlines()]

        launch(queries, False)
        manifest.write_text(json.dumps(record), encoding="utf8")
        launch(queries, False)
        exe.write_bytes(b"bad build")
        launch(queries, False)
        shutil.copyfile(LEAN / ".lake/build/bin/protagonist.exe", exe)
        manifest.write_text(json.dumps(dict(record, 启用=False)), encoding="utf8")
        launch(queries, False)
        manifest.write_text(json.dumps(record), encoding="utf8")
        received = launch(queries)
        require([r["version"] for r in received] == [1, 2, 2] and
                all(r["status"] == "partial" for r in received), "版本或状态不符")
        require([len(r["results"]) for r in received] == [1, 1, 0], "新版首批未恢复或续批重发")
        later = json.loads(queries.splitlines()[1])
        later["op"] = "open"
        later.pop("version")
        again, = launch((json.dumps(later) + "\n").encode())
        require(again["version"] == 1 and again["results"] == received[1]["results"], "重开不同")
    require(not work.exists(), "临时目录未清理")
    print("缺清单、缺程序、异版、停用标记均阻断。仅凭单席记录重开，候选和游戏键一致。")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("需开启断言")
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("--record", action="store_true", help="验收通过后写发布清单")
    record = args.parse_args().record
    result = verify()
    if record:
        subprocess.run([sys.executable, "-B", "-X", "utf8", "audit/algebra/verify.py", "--strict"],
                       cwd=LEAN, check=True)
        from history_gate import check, negative, replay
        check()
        negative()
        replay(LEAN / ".lake/build/bin/forward.exe")
        require(result == verify(), "复验期间记录变化")
    else:
        require(result == read("release.json"), "封存记录变化或已停用")
    exercise(result)
    if record:
        (HERE / "release.json").write_text(json.dumps(result, ensure_ascii=False, indent=2) + "\n",
                                           encoding="utf8", newline="\n")
    print("核对完成", result["protagonist.exe"])
