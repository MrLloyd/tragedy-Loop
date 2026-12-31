"""E788 第四层有界原史复测。各程序原输出照录，另存忽略对象摘要后的差集。"""
from hashlib import sha256
from pathlib import Path
import json
import subprocess
import sys
from BoundedRun import BUILD, LEAN, HERE, snapshot

EXPECTED = "e7888239558c5835a0f2caeadc4f8fe09cbe66ad30e8ac4dd11ec2e8871dfb2d"
FILES = ["BoundedAbility","BoundedEarly","BoundedChoices","BoundedRules","BoundedRun"]


def inputs():
    items = [
        "BoundedAbility.lean", "BoundedEarly.lean", "BoundedChoices.lean", "BoundedRules.lean",
        "BoundedInputs.jsonl", "ActionMatrix.lean", "BoundedMore.py", "BoundedE788.py",
        "../choice-events.jsonl", "../fixtures/spent.json",
    ]
    return {f: sha256((HERE / f).read_bytes()).hexdigest() for f in items}


def main(dest):
    link = BUILD / "bin/protagonist.exe.rsp"
    lines = link.read_bytes().splitlines()
    start = snapshot(lines)
    files = inputs()
    if start["sha256"][".lake/build/bin/protagonist.exe"] != EXPECTED:
        raise RuntimeError("生产版不是本报告复验的 E788")
    if dest.exists():
        raise FileExistsError(dest)
    results = {"正式对象":start,"验收输入":files,"分组":{}}
    for name in FILES:
        print("开始", name, flush=True)
        driver = [HERE / "BoundedRun.py"] if name == "BoundedRun" else [HERE / "BoundedMore.py",name]
        run = subprocess.run([sys.executable,"-B","-X","utf8",*driver], cwd=LEAN, capture_output=True,
                             encoding="utf8", errors="strict")
        group = {"退出码":run.returncode,"标准错误":run.stderr.splitlines()}
        results["分组"][name] = group
        if run.returncode:
            group["标准输出"] = run.stdout.splitlines()
            print("失败", name, run.stderr[-1200:], flush=True)
            continue
        if name == "BoundedRun":
            actual = json.loads(run.stdout)
            if any(actual[key] != value for key, value in start.items()):
                raise ValueError("历史组对象摘要不符")
            prior = json.loads((HERE / "BoundedResults.json").read_text(encoding="utf8"))
            if prior["每组三项"] != actual["每组三项"]:
                raise ValueError("历史组输出结构变化")
            got, want = actual["复算记录"], prior["复算记录"]
        else:
            actual = run.stdout.splitlines()
            if actual[-1] != start["对象联合摘要"]:
                raise ValueError("补充组对象摘要不符")
            got = actual[:-1]
            want = (HERE / f"{name}.txt").read_text(encoding="utf8").splitlines()[:-1]
        group.update({"实测":got,"原有缺失":[v for v in want if v not in got],
                      "新增":[v for v in got if v not in want],"同序同重":got == want})
        print("同序同重",name,len(got),group["同序同重"],flush=True)
    if lines != link.read_bytes().splitlines() or snapshot(lines) != start or inputs() != files:
        raise RuntimeError("正式对象、输入、验收源码变化")
    with dest.open("x",encoding="utf8",newline="\n") as file:
        json.dump(results,file,ensure_ascii=False,indent=2)
        file.write("\n")
    if not all(group.get("同序同重") for group in results["分组"].values()):
        raise RuntimeError("检出同版实测和旧记录的差异，请按分组追查")


if __name__ == "__main__":
    main(Path(sys.argv[1]))
