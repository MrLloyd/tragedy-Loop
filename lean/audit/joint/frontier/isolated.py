"""空目录构建候选。只在临时副本还原封存文件的换行，原树和正式清单保持不动。"""
from pathlib import Path
import hashlib
import json
import shutil
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import clean

def main():
    if not __debug__:
        raise RuntimeError("验收必须开启断言")
    src = clean.LEAN
    release = json.loads(clean.RELEASE.read_bytes())
    clean.TOOLS = Path(shutil.which("lake.exe")).resolve().parent
    with tempfile.TemporaryDirectory(prefix="frontier-") as tmp:
        base = Path(tmp).resolve()
        tree = base / "input"
        work = base / "build"
        work.mkdir()
        files = {src / k for k in release["源码"]}
        files.update((src / "lean-toolchain", src / "protagonist.toml"))
        files.update(p for lib in clean.LIBS for p in (src / lib).rglob("*.lean"))
        original = {}
        changed = {}
        for p in sorted(files):
            name, digest = clean.stage(p, tree)
            original[name] = digest
            expected = release["源码"].get(name, digest)
            if digest != expected:
                data = p.read_bytes().replace(b"\r\n", b"\n")
                assert hashlib.sha256(data).hexdigest() == expected, name
                changed[name] = digest
                (tree / name).write_bytes(data)
        for p in (HERE.parent / "FailureCheck.lean", HERE.parent / "fixtures/same.json"):
            clean.stage(p, tree)
        clean.HERE = tree / "audit/joint"
        clean.LEAN = tree
        check = clean.check_source()
        env = clean.environment(work)
        result = clean.isolation(work, env, check, False)
        assert result["联合入口"] == clean.sha(src / ".lake/build/bin/protagonist.exe")
        clean.LEAN = src
        cases = [HERE.parent / "HistoryCases.lean", src / "tests/configs.json",
                 HERE.parent / "fixtures/spent.json"]
        result["历史输入"] = dict(clean.stage(p, work) for p in cases)
        clean.run(work, env, clean.TOOLS / "lake.exe", "-f", "protagonist.toml", "build", "historyCases")
        print("逐历史双向求差", flush=True)
        histories = clean.run(work, env, work / ".lake/build/bin/historyCases.exe")
        rows = histories.splitlines()
        assert sum("连续追加" in row for row in rows) == 36
        assert any("已耗支空" in row for row in rows)
        assert sum("医生①" in row for row in rows) == 2
        for name, digest in {**original, **result["历史输入"]}.items():
            assert clean.sha(src / name) == digest, name
        result["仅临时副本恢复封存换行的文件数"] = len(changed)
        result["独立历史差分"] = rows
        result["验收脚本"] = {p.name: clean.sha(p) for p in
                            (Path(__file__), HERE.parent / "protocol.py", HERE.parent / "clean.py")}
    assert not base.exists()
    (HERE / "isolated.json").write_text(json.dumps(result, ensure_ascii=False, indent=2) + "\n",
                                        encoding="utf8", newline="\n")
    print("隔离构建与差分通过，临时目录已清理")

if __name__ == "__main__":
    main()
