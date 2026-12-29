"""在同树重建地址证书，再核对跨请求记忆的关系证明。"""
import os
from pathlib import Path
import re
import subprocess

here = Path(__file__).resolve().parent
lean = here.parents[3]
lib = lean / ".lake/build/lib/lean"
env = dict(os.environ, LEAN_NUM_THREADS="2", TEMP=str(lean), TMP=str(lean))
allowed = {"propext", "Classical.choice", "Quot.sound"}


def run(*args):
    p = subprocess.run(args, cwd=lean, env=env, encoding="utf-8",
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    print(p.stdout, end="")
    p.check_returncode()
    return p.stdout


def verify(path, namespace, roots, build=False):
    src = path.read_text(encoding="utf-8-sig")
    names = re.findall(r"^theorem (\S+)", src, re.M)
    if not roots.issubset(names) or re.search(r"\b(sorry|admit|axiom|native_decide)\b", src):
        raise SystemExit(f"核查根缺失或有禁用声明 {path}")
    for directive in ("#check", "#print axioms"):
        if re.findall(rf"^{directive} (\S+)", src, re.M) != names:
            raise SystemExit(f"{directive} 清单不符 {path}")
    rel = path.relative_to(lean)
    args = []
    if build:
        obj = lib / rel.with_suffix(".olean")
        obj.parent.mkdir(parents=True, exist_ok=True)
        args = ["-o", obj]
    out = run("lean", *args, rel)
    for name in names:
        root = f"Joint.StepReuse.Traversal.{namespace}.{name}"
        if f"'{root}' does not depend on any axioms" in out:
            continue
        match = re.search(rf"'{re.escape(root)}' depends on axioms:\s*\[([^\]]*)\]", out)
        if not match or not set(re.split(r",\s*", match[1])) <= allowed:
            raise SystemExit(f"传递公理核查失败 {root}")
    print(f"{namespace} 通过 {len(names)} 项")


if "version 4.19.0," not in run("lean", "--version"):
    raise SystemExit("请使用 Lean 4.19.0")
run("lake", "-f", "protagonist.toml", "build", "+Protagonist.Protocol:olean")
env["LEAN_PATH"] = str(lib)
session = Path("audit/joint/reuse/SessionCheck.lean")
obj = lib / session.with_suffix(".olean")
obj.parent.mkdir(parents=True, exist_ok=True)
run("lean", "-o", obj, session)
verify(here.parent / "address/Proof.lean", "Audit", {"issued", "hintTickets", "fullTickets"}, True)
verify(here.parent / "address-eq/Proof.lean", "Compare", {"promptTickets", "treesTickets", "workEq",
                                      "runEq", "committedEq", "coldWarm"}, True)
verify(here / "Proof.lean", "ProtocolAudit", {"success", "moreEq", "handleEq", "requestEq", "finite"})
for path in (here / "README.md", lean.parent / "NOTES.md", lean.parent / "DONE.md"):
    for link in re.findall(r"\]\(([^)]+)\)", path.read_text(encoding="utf-8-sig")):
        if not (path.parent / link).exists():
            raise SystemExit(f"链接失效 {link}")
print("链接核查通过")


