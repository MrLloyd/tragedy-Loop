"""复编译入口、核验定理签名和传递公理。详情见 verification.md。"""
import argparse
import json
import os
import re
import subprocess
from pathlib import Path

from clean import HERE, LEAN, TOOLS, check_source, sha


def lake(*args):
    env = dict(os.environ, PATH=str(TOOLS) + os.pathsep + os.environ["PATH"])
    p = subprocess.run([TOOLS / "lake.exe", "-f", "protagonist.toml", *args],
                       cwd=LEAN, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                       encoding="utf8", errors="replace")
    if p.returncode or "uses 'sorry'" in p.stdout:
        raise RuntimeError(p.stdout[-4000:])
    return p.stdout


def roots(name):
    result = lake("env", "lean", f"audit/joint/{name}.lean")
    matches = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", result)
    count = (HERE / (name + ".lean")).read_text("utf8").count("#print axioms")
    if not count or count != len(matches):
        raise ValueError(result)
    out = {}
    for decl, values in matches:
        deps = sorted(values.split(", "))
        if not set(deps) <= {"propext", "Quot.sound", "Classical.choice"}:
            raise ValueError((decl, deps))
        out[decl] = deps
    print(name, len(matches), "项传递检查通过", flush=True)
    return out


def audit(candidate=False):
    check_source(candidate)
    lake("build", "protagonist", "Protagonist.Projection", "Protagonist.Occurrence")
    files = sorted((LEAN / "Protagonist").glob("*.lean"))
    for path in files:
        code = path.read_text("utf8")
        if re.search(r"\b(axiom|sorry|admit|native_decide|unsafe|partial\s+def)\b", code):
            raise ValueError(path)
    files += [LEAN / "protagonist.toml", HERE / "Theorems.lean", HERE / "CastingProof.lean",
              HERE / "Run.lean", Path(__file__).resolve()]
    declarations = {**roots("Theorems"), **roots("CastingProof"), **roots("Run")}
    required = {"Joint." + k for k in (
        "Session.key_union_iff", "Session.history_union_iff", "Session.pending_iff", "Session.eventual_hit",
        "Session.append_covered", "per_history", "report_iff", "Session.batch_ok", "universal_iff", "forest_total",
        "forest_complete", "forest_fast_complete", "forest_sound", "writing_surj", "search_iff", "Support.propagate_iff", "Make.assigned_pages_iff",
        "preparation_pages_iff", "choicesWith_exact", "Matching.mask_iff", "Occurrence.limit_iff", "Occurrence.interval_support")}
    if not required <= declarations.keys():
        raise ValueError(required - declarations.keys())
    return {"入口": sha(LEAN / ".lake/build/bin/protagonist.exe"),
            "相关文件": {p.relative_to(LEAN).as_posix(): sha(p) for p in files},
            "传递公理": declarations}


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("需开启断言")
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--record", action="store_true")
    p.add_argument("--candidate", action="store_true", help="核对当前未发布源码，另存验收结果")
    args = p.parse_args()
    rec = args.record
    result = audit(args.candidate)
    path = HERE / ("history-proofs.json" if args.candidate else "proofs.json")
    if rec:
        path.write_text(json.dumps(result, ensure_ascii=False, indent=2) + "\n", "utf8", newline="\n")
    elif json.loads(path.read_bytes()) != result:
        raise ValueError("定理、源文件或构建摘要变化，请复查调用前提和反例")
    print(len(result["传递公理"]), "个独立声明，入口", result["入口"])
