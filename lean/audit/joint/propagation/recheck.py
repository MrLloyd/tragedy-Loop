"""从空目录构建实际入口，随后编译验收。独立留存所有失败，不签发清单。"""
import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
import json
from pathlib import Path
import subprocess
import sys
import tempfile
from time import perf_counter

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT.parent))
import clean
import history_cost

OLD = ["stageCases", "ruleCases", "choiceGroups", "moveOrder", "historyCases",
       "continuationCases", "failureCheck"]
FILES = ["StageCases", "rule_cases", "ChoiceGroups", "MoveOrder", "HistoryCases",
         "Continuation", "FailureCheck"]


def verify(report):
    if not __debug__:
        raise RuntimeError("须开启 Python 断言")
    release = clean.check_source()
    results = {"脚本": clean.sha(Path(__file__)), "正向": clean.sha(clean.RELEASE), "验收": {}}
    if report.exists():
        raise FileExistsError(report)

    def save():
        report.write_text(json.dumps(results, ensure_ascii=False, indent=2) + "\n",
                          encoding="utf8", newline="\n")

    with tempfile.TemporaryDirectory(prefix="joint-check-prop-") as tmp:
        work = Path(tmp).resolve()
        env = clean.environment(work)
        lake = clean.TOOLS / "lake.exe"
        tool = str(lake)
        env["LEAN_NUM_THREADS"] = "5"
        run = lambda *args: clean.run(work, env, *args)
        assert not tuple(work.iterdir())
        data = [clean.LEAN / "lean-toolchain", clean.LEAN / "protagonist.toml"]
        for lib in clean.LIBS:
            data.extend(sorted((clean.LEAN / lib).rglob("*.lean")))
        hashes = dict(clean.stage(p, work) for p in data)
        results["编译器"] = run(clean.TOOLS / "lean.exe", "--version")
        assert results["编译器"] == release["编译器"]
        results["联合"] = {k: v for k, v in hashes.items() if k.startswith("Protagonist/")}
        results["启动器"] = clean.sha(clean.LEAN / "Protagonist/run_protagonist.py")
        cases = sorted(p for p in ROOT.glob("*.lean")
                       if "def main " in p.read_text("utf8") and not p.is_symlink())
        extras = [clean.HERE / (x + ".lean") for x in FILES]
        fixtures = [ROOT / "ReviewRepeat.json", ROOT / "ReviewDisclosure.json", ROOT / "BoundedInputs.jsonl",
                    clean.LEAN / "audit/isolated.json", clean.LEAN / "tests/configs.json",
                    clean.HERE / "frontier/silver.json", clean.LEAN / "AlgebraMain.lean",
                    clean.LEAN / "audit/algebra/review_flow.py",
                    *(clean.HERE / f"{name}.py" for name in
                      ("rule_cases", "history_protocol", "choice_order", "protocol")),
                    *(clean.HERE / f"{name}.txt" for name in
                      ("rule-results", "history-cases", "stage-cases")),
                    *sorted((clean.HERE / "fixtures").glob("*.json")),
                    *sorted(clean.HERE.glob("*.jsonl"))]
        print("空目录构建入口", len(hashes), flush=True)
        log = run(tool, "-f", "protagonist.toml", "build", "protagonist")
        assert "uses 'sorry'" not in log
        bins = work / ".lake/build/bin"
        assert [p.name for p in bins.glob("*.exe")] == ["protagonist.exe"]
        lib = work / ".lake/build/lib/lean"
        linked = sorted(p.relative_to(lib).with_suffix(".lean").as_posix() for p in lib.rglob("*.olean"))
        assert set(linked) <= hashes.keys()
        assert not json.loads((work / "lake-manifest.json").read_bytes())["packages"]
        results["入口模块"] = linked
        history_cost.LEAN = work
        results["实测"] = history_cost.measure()
        print("入口", results["实测"]["程序"], flush=True)
        results["抽取"] = dict(clean.stage(p, work) for p in [*cases, *extras, *fixtures])
        save()
        libraries = "".join(f'\n[[lean_lib]]\nname = "{lib}"\n' for lib in clean.BASE)
        (work / "oracle.toml").write_text(
            'name = "protagonist"\nversion = "0.1.0"\n' + libraries +
            '\n[[lean_exe]]\nname = "forward"\nroot = "AlgebraMain"\n'
            'moreLinkArgs = ["-Wl,--no-insert-timestamp"]\n', encoding="utf8")
        run(tool, "-f", "oracle.toml", "build", "forward")
        oracle = bins / "forward.exe"
        results["正向程序"] = clean.sha(oracle)
        assert results["正向程序"] == release["程序"]["forward"]
        documents = []
        for second, commands in zip([True, False], json.loads(
                (work / "audit/joint/propagation/ReviewRepeat.json").read_bytes()), strict=True):
            raw = "".join(json.dumps(c, ensure_ascii=False) + "\n" for c in commands)
            rows = subprocess.check_output([oracle], input=raw.encode(), cwd=work, env=env)
            _, expanded, final = [json.loads(line)["ok"] for line in rows.splitlines()]
            assert len(final["log"]) == (109 if second else 100)
            documents.append(dict(second=second, config=commands[0]["config"], labels=expanded["labels"]))
        repeat = work / "areas.json"
        repeat.write_text(json.dumps(documents, ensure_ascii=False), encoding="utf8")
        results["区域原标签"] = clean.sha(repeat)
        spec = (work / "protagonist.toml").read_text("utf8")
        spec += '\n[[lean_exe]]\nname = "failureCheck"\nroot = "audit.joint.FailureCheck"\n'
        for case in cases:
            spec += f'\n[[lean_exe]]\nname = "{case.stem}"\nroot = "audit.joint.propagation.{case.stem}"\n'
        (work / "audit.toml").write_text(spec, encoding="utf8")
        scripts = {"ruleCases": "rule_cases", "choice_order": "choice_order",
                   "history_protocol": "history_protocol"}
        outputs = {"ruleCases": "rule-results", "historyCases": "history-cases",
                   "stageCases": "stage-cases"}
        names = [*(c.stem for c in cases), *OLD]
        log = run(tool, "-f", "audit.toml", "build", *names)
        assert "uses 'sorry'" not in log
        priority = ["history_protocol", "BoundedHistory", "historyCases", "ruleCases"]
        order = priority + [n for n in names if n not in priority] + ["choice_order"]

        def replay(name):
            start = perf_counter()
            row = {}
            try:
                if name not in ("choice_order", "history_protocol"):
                    exe = bins / (name + ".exe")
                    row["入口"] = clean.sha(exe)
                    cmd = [exe]
                if name in scripts:
                    cmd = [sys.executable, "-B", "-X", "utf8",
                           work / f"audit/joint/{scripts[name]}.py", "--forward", oracle]
                if name == "ReviewRepeat":
                    cmd.append(repeat)
                if name == "ReviewFault":
                    cmd.extend(["dual", "domains", "progress", "renew", "silent", "wake"])
                proc = subprocess.run(cmd, cwd=work, env=env, timeout=1800, encoding="utf8",
                                      errors="replace", stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
                row["返回"] = proc.returncode
                row["输出"] = proc.stdout.splitlines()
                if name in outputs:
                    ref = work / f"audit/joint/{outputs[name]}.txt"
                    row["与封存逐行相同"] = row["输出"] == ref.read_text("utf-8-sig").splitlines()
                    assert row["与封存逐行相同"], ref.name
            except (AssertionError, RuntimeError, subprocess.TimeoutExpired) as exc:
                row["错误"] = str(exc)
            row["秒"] = round(perf_counter()-start, 3)
            print(name, row.get("返回", "未运行"), row["秒"], flush=True)
            return name, row

        with ThreadPoolExecutor(max_workers=4) as pool:
            for future in as_completed([pool.submit(replay, n) for n in order]):
                name, row = future.result()
                results["验收"][name] = row
                save()
        assert clean.sha(bins / "protagonist.exe") == results["实测"]["程序"]
        results["期间变更"] = [p for p, digest in {**hashes, **results["抽取"]}.items()
                              if clean.sha(clean.LEAN / p) != digest]
    assert not work.exists()
    results["隔离目录已清理"] = True
    save()
    assert not results["期间变更"], results["期间变更"]
    assert all(row.get("返回") == 0 and "错误" not in row for row in results["验收"].values()), "存在未通过的验收"


if __name__ == "__main__":
    options = argparse.ArgumentParser()
    options.add_argument("--save", type=Path, default=ROOT / "recheck.json")
    verify(options.parse_args().save)
