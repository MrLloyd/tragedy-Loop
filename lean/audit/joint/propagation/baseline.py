"""从当前工作树的空构建复测联合入口。只向 stdout 输出新记录。"""
import hashlib
import json
import platform
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import clean
import history_cost


def measurement():
    assert sys.version_info[:2] == (3, 12)
    release = clean.check_source()
    with tempfile.TemporaryDirectory(prefix="joint-prop-") as directory:
        work = Path(directory).resolve()
        env = clean.environment(work)
        run = lambda *args: clean.run(work, env, *args)
        lean = run(clean.TOOLS / "lean.exe", "--version")
        assert lean == release["编译器"]
        lake = clean.TOOLS / "lake.exe"
        version = run(lake, "--version")
        inputs = [clean.LEAN / "lean-toolchain", clean.LEAN / "protagonist.toml"]
        for lib in clean.LIBS:
            inputs.extend(sorted((clean.LEAN / lib).rglob("*.lean")))
        assert not tuple(work.iterdir())
        copied = dict(clean.stage(p, work) for p in inputs)
        assert not (work / ".lake").exists()
        joint = {k: v for k, v in copied.items()
                 if k.split("/")[0] not in clean.BASE}
        joint["Protagonist/run_protagonist.py"] = clean.sha(
            clean.LEAN / "Protagonist/run_protagonist.py")
        summary = "".join(f"{joint[k]}  lean/{k}\n" for k in sorted(joint))
        digest = hashlib.sha256(summary.encode()).hexdigest()
        print("已封存本次隔离输入", digest, file=sys.stderr, flush=True)
        log = run(lake, "-f", "protagonist.toml", "build", "protagonist")
        assert "uses 'sorry'" not in log and "error:" not in log
        assert not json.loads((work / "lake-manifest.json").read_bytes())["packages"]
        assert [p.name for p in (work / ".lake/build/bin").glob("*.exe")] == ["protagonist.exe"]
        lib = work / ".lake/build/lib/lean"
        deps = sorted(p.relative_to(lib).with_suffix(".lean").as_posix()
                      for p in lib.rglob("*.olean"))
        assert "Protagonist/Main.lean" in deps and "Rules/Round.lean" in deps
        assert set(deps) <= copied.keys()
        assert all(clean.sha(work / k) == v for k, v in copied.items())
        history_cost.LEAN = work
        return {"编译器": lean, "Lake": version, "Python": platform.python_version(),
                "正向": clean.sha(clean.RELEASE), "联合摘要": digest, "联合文件": joint,
                "依赖": deps, "实测": history_cost.measure()}


if __name__ == "__main__":
    print(json.dumps(measurement(), indent=2, ensure_ascii=False))
