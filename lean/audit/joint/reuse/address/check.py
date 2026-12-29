"""从本树的 Lean 模块复验地址，不构建求解器入口。"""
import os
from pathlib import Path
import re
import subprocess

here = Path(__file__).resolve().parent
lean = here.parents[3]
lib = Path(".lake/build/lib/lean")
env = dict(os.environ, LEAN_NUM_THREADS="2")


def run(*args):
    result = subprocess.run(args, cwd=lean, env=env, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, encoding="utf-8")
    print(result.stdout, end="")
    result.check_returncode()
    return result.stdout


run("lake", "-f", "protagonist.toml", "build", "+Protagonist.Protocol:olean")
env["LEAN_PATH"] = str(lib)
session = Path("audit/joint/reuse/SessionCheck.lean")
obj = lib / session.with_suffix(".olean")
obj.parent.mkdir(parents=True, exist_ok=True)
run("lean", "-o", obj, session)
proof = here / "Proof.lean"
src = proof.read_text(encoding="utf-8-sig")
names = re.findall(r"^theorem (\S+)", src, re.M)
for cmd in ("#check", "#print axioms"):
    if re.findall(rf"^{cmd} (\S+)", src, re.M) != names:
        raise SystemExit(f"{cmd} 清单不完整")
if not {"hintTickets", "fullTickets", "issued", "repeatAddress"} <= set(names):
    raise SystemExit("缺少验收根")
out = run("lean", proof.relative_to(lean))
allowed = {"propext", "Classical.choice", "Quot.sound"}
for name in names:
    root = "Joint.StepReuse.Traversal.Audit." + name
    if f"'{root}' does not depend on any axioms" in out:
        continue
    found = re.search(rf"'{re.escape(root)}' depends on axioms:\s*\[([^\]]*)\]", out)
    if not found or not set(re.split(r",\s*", found[1])) <= allowed:
        raise SystemExit(f"公理核对失败 {root}")
for path in (here / "README.md", lean.parent / "DONE.md", lean.parent / "NOTES.md"):
    if path.exists():
        for link in re.findall(r"\]\(([^)]+)\)", path.read_text(encoding="utf-8-sig")):
            if not (path.parent / link).exists():
                raise SystemExit(f"链接失效 {link}")
print(f"通过 {len(names)} 个定理的类型与传递公理检查")
