"""只读比对正式基线与独立构建。先运行 build.py，再用本脚本核对结果。"""
import json
import re
import sys
from pathlib import Path
from common import LEAN, BIN

HERE = LEAN / "HistoryRules"
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(LEAN / "audit/algebra"))
import build
import verify


def check():
    expected = verify.data("release.json")
    for label, value in [("源码", verify.source(LEAN)), ("输入", verify.inputs()),
                         ("程序", verify.artifacts(LEAN))]:
        different = sorted(k for k in value.keys() | expected[label].keys()
                           if value.get(k) != expected[label].get(k))
        if different:
            raise ValueError((label, different[:10]))
        print(f"正向受审{label} {len(value)} 项一致")

    sources = [src for lib in build.LIBS for src in (LEAN / lib).glob("*.lean")]
    sources.extend(LEAN / "Inverse" / (mod + ".lean") for mod in build.BASE)
    inputs = {src.relative_to(LEAN): src for src in sources}
    inputs.update({src.name: src for src in (LEAN / "lean-toolchain",
                   LEAN / "lake-manifest.json", HERE / "lakefile.toml")})
    for rel, src in inputs.items():
        if src.read_bytes() != (build.OUT / rel).read_bytes():
            raise ValueError(f"构建镜像与 {rel} 不一致")
    print(f"独立构建镜像 {len(inputs)} 项一致")

    trace = BIN.parent / "lib/lean/HistoryRules/Check.trace"
    logs = json.loads(trace.read_bytes())["log"]
    names = re.findall(r"^#print axioms (\S+)", (HERE / "Check.lean").read_text("utf8"), re.M)
    seen = {}
    for entry in logs:
        line = entry["message"]
        if entry["level"] in ("error", "warning") or "sorry" in line:
            raise ValueError(line)
        m = re.search(r"'(HistoryRules\.[^']+)' depends on axioms: \[([^\]]*)\]", line)
        if m:
            axioms = m[2].split(", ")
            if set(axioms) - verify.ALLOWED:
                raise ValueError(line)
            seen[m[1]] = axioms
    if list(seen) != names or "HistoryRules.Wire.request_ok" not in seen:
        raise ValueError("审查定理集合不完整")
    print(f"传递公理 {len(seen)} 项")
    for name, ax in seen.items():
        print(name, " ".join(ax))
    for name in ("historyRules.exe", "historyBench.exe"):
        print(name, verify.sha(BIN / name))
    for name in build.BASE:
        src = LEAN / "Inverse" / (name + ".lean")
        print(src.relative_to(LEAN).as_posix(), verify.sha(src))


if __name__ == "__main__":
    check()
