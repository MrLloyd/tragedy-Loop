"""用同一组回收定理核对原表达与错误副本。目录退出时自动清理。"""
from pathlib import Path
import os
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]
definition = (ROOT / "Rules/DealPlace.lean").read_text(encoding="utf-8")
proof = (ROOT / "Rules/DealProof.lean").read_text(encoding="utf-8")
recovery = definition[definition.index("def recovery ("):definition.index("def returnZones")]
assert recovery.count('vacant "手中"') == 1
theorems = proof[proof.index("def handValue"):proof.index("end Rule.Deal")]
head = "import Probe\nimport Space.Binding\nnamespace Rule.Deal\n"

for key, expr in (("原表达", recovery), ("误入已用", recovery.replace('vacant "手中"', 'vacant "已用"'))):
    with tempfile.TemporaryDirectory(dir=ROOT / "audit/algebra", prefix="deal-test-") as tmp:
        cwd = Path(tmp)
        env = {**os.environ, "LEAN_PATH": os.pathsep.join([str(cwd), str(ROOT / ".lake/build/lib/lean")])}
        (cwd / "Probe.lean").write_text(definition.replace(recovery, expr), encoding="utf-8")
        subprocess.run(["lean", "Probe.lean", "-o", "Probe.olean"],
                       cwd=cwd, env=env, check=True)
        result = subprocess.run(["lean", "--stdin"], cwd=cwd, env=env, capture_output=True,
                                encoding="utf-8", input=head + theorems + "\nend Rule.Deal\n")
    log = result.stdout + result.stderr
    if key == "原表达":
        if result.returncode:
            raise RuntimeError(log)
    elif not (result.returncode and "unsolved goals" in log and log.count("⊢ False") == 2):
        raise RuntimeError("应因实际去向错误而拒绝，输出为 " + log)
    print(f"{key} Lean exit={result.returncode}")
