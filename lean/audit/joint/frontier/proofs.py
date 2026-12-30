"""检查同版入口、定理签名、真实调用和传递公理，输出候选验收记录。"""
from pathlib import Path
import json
import re
import shutil
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import prove
from clean import LEAN, sha

def main():
    if not __debug__:
        raise RuntimeError("验收须开启断言")
    prove.TOOLS = Path(shutil.which("lake.exe")).resolve().parent
    native = LEAN / ".lake/build/bin/protagonist.exe"
    before = sha(native)
    groups = ["Theorems", "CastingProof", "Run", "frontier/Check", "frontier/Entry"]
    sources = sorted((LEAN / "Protagonist").rglob("*.lean"))
    sources += [HERE.parent / (name + ".lean") for name in groups]
    files = sources + [Path(__file__), LEAN / "protagonist.toml", HERE.parent / "prove.py"]
    inputs = {p.relative_to(LEAN).as_posix(): sha(p) for p in files}
    for p in sources:
        assert not re.search(r"\b(axiom|sorry|admit|native_decide|unsafe|partial\s+def)\b",
                             p.read_text("utf8")), p
    prove.lake("build", "protagonist", "Protagonist.FrontierTrace", "Protagonist.Projection",
               "Protagonist.Occurrence")
    roots = {}
    for g in groups:
        roots.update(prove.roots(g))
    assert {"Joint.per_history", "Joint.Session.history_union_iff", "Joint.Session.key_union_iff",
            "Joint.Session.visit_ok", "Joint.Session.batch_ok", "Joint.report_iff",
            "Joint.FrontierTrace.Trace.no_replay", "Joint.Frontier.Good.complete",
            "Audit.Frontier.partition", "Audit.Frontier.opened"} <= roots.keys()
    assert any("request" in k and "FrontierEntry" in k for k in roots)
    assert all(sha(LEAN / p) == dig for p, dig in inputs.items())
    assert sha(native) == before
    record = {"入口": before, "相关文件": inputs, "传递公理": roots}
    (HERE / "proofs.json").write_text(json.dumps(record, ensure_ascii=False, indent=2) + "\n",
                                      encoding="utf8", newline="\n")
    print(len(roots), "项声明，入口", before)

if __name__ == "__main__":
    main()
