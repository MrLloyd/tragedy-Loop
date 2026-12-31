"""复编入口和分项证明并检查内核打印的传递公理。历史清单保持只读。"""
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
LEAN = HERE.parents[2]
TOOLS = LEAN.parent / ".tools/lean-4.19.0-windows/bin"
LAKE = [TOOLS / "lake.exe", "-f", "protagonist.toml"]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def digest(p):
    return sha256(p.read_bytes()).hexdigest()


def run(cmd):
    proc = subprocess.run(cmd, cwd=LEAN, encoding="utf8", errors="replace", stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, env=dict(os.environ, PATH=str(TOOLS) +
                          os.pathsep + os.environ["PATH"], LEAN_NUM_THREADS="4"))
    if proc.returncode or "uses 'sorry'" in proc.stdout or "sorryAx" in proc.stdout:
        raise RuntimeError(proc.stdout[-3000:])
    return proc.stdout


def verify():
    cases = sorted(HERE.glob("*Theorems.lean"))
    modules = sorted({m for p in cases for m in
                      re.findall(r"^import (Protagonist\.\w+)", p.read_text("utf8"), re.M)})
    files = [*cases, Path(__file__), *sorted((LEAN / "Protagonist").glob("*.lean"))]
    before = {str(p.relative_to(LEAN).as_posix()): digest(p) for p in files}
    version = run([TOOLS / "lean.exe", "--version"]).strip()
    if "version 4.19.0" not in version:
        raise RuntimeError(version)
    run([*LAKE, "build", *modules])
    results = {}
    for p in cases:
        log = run([*LAKE, "env", "lean", p.relative_to(LEAN)])
        records = re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", log)
        count = len(re.findall(r"^#print axioms ", p.read_text("utf8"), re.M))
        if not count or len(records) != count:
            raise ValueError((p.name, count, len(records), log[-320:]))
        rows = []
        for name, uses in records:
            dependencies = [x.strip() for x in uses.split(",") if x.strip()]
            if not set(dependencies) <= ALLOWED:
                raise ValueError((name, uses))
            rows.append([name, dependencies])
        results[p.name] = rows
        print(p.name, count, flush=True)
    if any(digest(LEAN / k) != v for k, v in before.items()):
        raise RuntimeError("复编期间文件变化")
    return {"Lean": version, "文件": before, "编译": modules, "公理": results}


if __name__ == "__main__":
    data = verify()
    if sys.argv[1:] == ["--save"]:
        (HERE / "theorems.json").write_text(json.dumps(data, ensure_ascii=False, indent=2)
                                             + "\n", encoding="utf8", newline="\n")
