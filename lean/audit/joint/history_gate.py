"""按正式正向清单核验第六步。独立复算只在临时目录构建，不签发清单。"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from clean import HERE, LEAN, TOOLS, check_source, environment, isolation, sha
from release import read, require, validate_records
from protocol import digest, request

BIN = LEAN / ".lake/build/bin"
PY = [sys.executable, "-B", "-X", "utf8"]
LAKE = [TOOLS / "lake.exe", "-f", "protagonist.toml"]


def negative():
    """临时目录自始至终没有可运行的求解程序。"""
    with tempfile.TemporaryDirectory(prefix="joint-negative-") as tmp:
        root = Path(tmp)
        runner = root / "Protagonist/run_protagonist.py"
        runner.parent.mkdir()
        shutil.copyfile(LEAN / "Protagonist" / runner.name, runner)
        receipt = root / "audit/joint/release.json"
        exe = root / ".lake/build/bin/protagonist.exe"
        receipt.parent.mkdir(parents=True)
        exe.parent.mkdir(parents=True)

        def reject(why):
            p = subprocess.run([*PY, runner], cwd=root, input=b"{}\n", capture_output=True, timeout=15)
            require(p.returncode == 1 and not p.stdout and why in p.stderr.decode(), why)

        reject("停用")
        record = {"启用": True, "protagonist.exe": sha(BIN / "protagonist.exe")}
        receipt.write_text(json.dumps(record), "utf8")
        reject("停用")
        exe.write_bytes(b"invalid build")
        reject("入口摘要不符")
        receipt.write_text(json.dumps(dict(record, 启用=False)), "utf8")
        reject("发布已停用")
    require(not root.exists(), "未清理拒绝测试目录")
    print("缺清单、缺程序、程序异版、明确停用均拒绝启动", flush=True)


def check():
    baseline = check_source()
    clean, bench = read("clean.json"), read("bench.json")
    require("仅候选验收" not in clean, "正式核验不能使用候选记录")
    validate_records(baseline, clean, read("proofs.json"), bench)
    before, after = read("history-before.json"), read("history-after.json")
    require(after["程序"] == clean["联合入口"] and after["计数入口"] == sha(BIN / "historyMeter.exe"),
            "测量程序不同")
    require(before["请求"] == after["请求"] == sha(HERE / "example.jsonl") and
            all(before[k] == after[k] for k in ("主机", "系统")), "基线环境或请求不同")
    def replies(run):
        return [(r["op"], r["keys"]) for r in run["逐次"]]
    require(replies(before) == replies(after), "协议测量键不一致")
    for name in ("Search.lean", "Observation.lean", "Stages.lean", "Cards.lean"):
        require(sha(LEAN / "Protagonist" / name) == before["源码"][name], f"首命中计数前提变化 {name}")
    same, spent = (read(f"fixtures/{name}.json") for name in ("same", "spent"))
    task = dict(test="sources", request=request(same["views"], "joint"), configs=[same["config"]],
                paths=[same["labels"][:90], spent["labels"]], depth=2)
    require(digest(task) == bench["对照"]["第二日放密"]["输入"], "计数目标变化")
    for v in task["request"]["views"]:
        del v["seat"]
    require(digest(task) == before["90至92"]["输入"], "基线目标不同")
    counts = json.loads(subprocess.check_output([BIN / "historyMeter.exe", "meter"], cwd=LEAN))
    counts.pop("含独立计数纳秒")
    require(counts == {k: v for k, v in after["90至92"].items() if k != "含独立计数纳秒"},
            "展开或冲突数变化")
    with (HERE / "rule-index.tsv").open(encoding="utf8") as f:
        require(sum(1 for _ in f) == 850, "规则索引不完整")
    print("正式记录、程序、输入与源码相符", clean["联合入口"], flush=True)
    return baseline


def replay(oracle):
    """独立进程读取同一组已核对的程序和输入，各自核对结果。"""
    def run(cmd, record=None):
        p = subprocess.run(cmd, cwd=LEAN, check=True, stdout=subprocess.PIPE,
                           env=dict(os.environ, PATH=str(TOOLS) + os.pathsep + os.environ["PATH"]))
        text = p.stdout.decode("utf8").splitlines()
        if record:
            wanted = (HERE / record).read_text("utf-8-sig").splitlines()
            require(text == wanted, f"{record} 与实际输出不符")
        print(record or next((Path(x).name for x in cmd if str(x).endswith((".lean", ".py"))),
                             Path(cmd[0]).name), text[-1] if text else "通过", flush=True)

    def indexes():
        run([*LAKE, "env", *PY, HERE / "rule_index.py"])
        run([*LAKE, "env", *PY, HERE / "stage_index.py"])
        run([*LAKE, "env", "lean", "--run", HERE / "PropagationCheck.lean"])

    with ThreadPoolExecutor(max_workers=3) as pool:
        jobs = [pool.submit(indexes)]
        for item in ("rule_cases", "history_protocol", "choice_order"):
            jobs.append(pool.submit(run, [*PY, HERE / f"{item}.py", "--forward", oracle],
                                    "rule-results.txt" if item == "rule_cases" else None))
        for item in ("historyMeter", "choiceGroups", "continuationCases", "moveOrder",
                     "stageCases", "historyCases"):
            output = {"historyCases": "history-cases.txt", "stageCases": "stage-cases.txt"}.get(item)
            jobs.append(pool.submit(run, [BIN / f"{item}.exe"], output))
        for job in jobs:
            job.result()
    p = subprocess.run([BIN / "protagonist.exe"], cwd=LEAN, check=True, stdout=subprocess.PIPE,
                       input=(HERE / "history-example.jsonl").read_bytes())
    rows = [json.loads(line) for line in p.stdout.splitlines()]
    require([(r["status"], r["version"]) for r in rows] ==
            [("partial", 1), ("partial", None), ("partial", 2), ("recorded", 2), ("partial", 2)]
            and rows[1]["temporary"], "三席示例失配")
    print("三席五次实际答复一致", flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("验收需开启断言")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--replay", action="store_true", help="空目录复建正向，复跑规则、协议与差分")
    args = parser.parse_args()
    baseline = check()
    negative()
    if args.replay:
        with tempfile.TemporaryDirectory(prefix="joint-oracle-") as tmp:
            work = Path(tmp).resolve()
            isolation(work, environment(work), baseline, oracle_only=True)
            oracle = work / ".lake/build/bin/forward.exe"
            replay(oracle)
            subprocess.run([*PY, HERE / "bench.py", "--forward", oracle],
                           cwd=LEAN, check=True)
        require(not work.exists(), "未清理复算目录")
        check()
    print("核对完成，未改写清单")
