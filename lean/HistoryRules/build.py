"""独立镜像与 Lake 构建。只读取源码，不读写主 Lake 构建目录。"""
import os
import shutil
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
LEAN = HERE.parent
TOOLS = LEAN.parent / ".tools"
OUT = TOOLS / "history-rules"
LIBS = ("Calculus", "Rules", "Finite", "Space", "HistoryRules")
BASE = ("Code", "Observation", "Identity", "Layers", "Solve", "Incremental")


def sync(src, dst):
    if not dst.exists() or src.read_bytes() != dst.read_bytes():
        dst.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(src, dst)


def build(args):
    env = dict(os.environ)
    env.pop("LEAN_PATH", None)
    env["PATH"] = str(TOOLS / "lean-4.19.0-windows" / "bin") + os.pathsep + env["PATH"]
    env.setdefault("LEAN_NUM_THREADS", "5")
    for lib in LIBS:
        for src in (LEAN / lib).glob("*.lean"):
            sync(src, OUT / lib / src.name)
    for mod in BASE:
        rel = Path("Inverse") / (mod + ".lean")
        sync(LEAN / rel, OUT / rel)
    for path in (LEAN / "lean-toolchain", LEAN / "lake-manifest.json", HERE / "lakefile.toml"):
        sync(path, OUT / path.name)
    subprocess.run([TOOLS / "lean-4.19.0-windows/bin/lake.exe", *args], cwd=OUT, env=env, check=True)


if __name__ == "__main__":
    build(sys.argv[1:] or ["build", "historyRules", "historyBench", "HistoryRules.Check"])
