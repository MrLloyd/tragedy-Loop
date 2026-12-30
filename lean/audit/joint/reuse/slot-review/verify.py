"""从仓库根运行。逐根清单和类型写到标准输出。"""
import os
from pathlib import Path
import re
import subprocess

here = Path(__file__).resolve().parent
lean = here.parents[3]
os.environ["LEAN_NUM_THREADS"] = "2"


def run(*args, source=None):
    result = subprocess.run(["lake", "-f", "protagonist.toml", *args],
                            cwd=lean, input=source, encoding="utf-8",
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    print(result.stdout, flush=True)
    result.check_returncode()
    return result.stdout


run("build", "Protagonist.SlotSupport:olean")
roots = []
for path in sorted((lean / "Protagonist").glob("Slot*.lean")):
    ns = []
    for line in path.read_text(encoding="utf-8-sig").splitlines():
        if line.startswith("namespace "):
            ns.append(line.split()[1])
        elif line.startswith("end "):
            ns.pop()
        elif match := re.match(r"^(?:theorem|def|abbrev|structure|inductive|lemma)\s+([^\s(:]+)", line):
            roots.append(".".join(ns + [match[1]]))
commands = ["import Protagonist.SlotSupport"]
for name in roots:
    commands.extend([f"#check @{name}", f"#print axioms {name}"])
report = run("env", "lean", "--stdin", source="\n".join(commands) + "\n")
for name in roots:
    if not re.search(re.escape("'" + name + "'") + r" (?:depends on|does not depend on)", report):
        raise RuntimeError(name)
for group in re.findall(r"depends on axioms:\s*\[([^]]*)\]", report):
    if set(re.split(r",\s*", group)) - {"propext", "Classical.choice", "Quot.sound"}:
        raise RuntimeError(group)
print("显式声明", len(roots), flush=True)
checks = sorted(here.parent.glob("Slot*Check.lean"))
if len(checks) != 8:
    raise RuntimeError("检查数量有变")
for path in checks + [here / "Witness.lean", here / "Review.lean"]:
    print(path.name, flush=True)
    run("env", "lean", str(path.relative_to(lean)))

