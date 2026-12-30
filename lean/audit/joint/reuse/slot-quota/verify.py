"""从本树复算。--quick 跳过七条长重放。"""
import argparse
import os
from pathlib import Path
import re
import subprocess
import tempfile

here = Path(__file__).resolve().parent
lean = here.parents[3]
os.environ["LEAN_NUM_THREADS"] = "2"


def run(*args, source=None):
    result = subprocess.run(args, cwd=lean, input=source, encoding="utf-8",
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    print(result.stdout, flush=True)
    result.check_returncode()
    return result.stdout


def audit(files, quick):
    names = ["SlotWitness.inferred", "Joint.Support.inference_eq",
             "Joint.SlotSupport.master_iff", "Joint.Support.propagate_iff"]
    source = "import Quota\n"
    for path in files:
        body = path.read_text(encoding="utf-8-sig")
        if re.search(r"\b(sorry|admit|axiom|native_decide)\b", body):
            raise ValueError(path)
        names.extend("Quota." + name for name in re.findall(
            r"^(?:def|theorem|inductive|lemma|structure|abbrev)\s+(\w+)", body, re.M))
        if path.stem != "Quota":
            if quick and path.stem == "Replay":
                body = re.sub(r"^#eval .*", "", body, flags=re.M)
            source += "\n" + body.replace("import Quota", "") + "\n"
    for name in names:
        source += f"#check @{name}\n#print axioms {name}\n"
    report = run("lean", "--stdin", source=source)
    for name in names:
        match = re.search(re.escape(f"'{name}'") +
                          r" (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",
                          report)
        if not match:
            raise ValueError(name)
        if match[1] and set(re.split(r",\s*", match[1])) - {
                "propext", "Classical.choice", "Quot.sound"}:
            raise ValueError(match[0])
    print("已核对声明", len(names))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--quick", action="store_true")
    args = parser.parse_args()
    if "version 4.19.0," not in run("lean", "--version"):
        raise RuntimeError("需要 Lean 4.19.0")
    run("lake", "-f", "protagonist.toml", "build", "Protagonist.SlotSupport:olean")
    with tempfile.TemporaryDirectory(dir=here) as tmp:
        os.environ["LEAN_PATH"] = os.pathsep.join([tmp, str(lean / ".lake/build/lib/lean")])
        for path in [here.parent / "slot-review/Witness.lean", here / "Quota.lean"]:
            run("lean", "-o", str(Path(tmp) / path.with_suffix(".olean").name),
                str(path.relative_to(lean)))
        files = [here / "Quota.lean", here / "Checks.lean"]
        files.append(here / "Replay.lean")
        audit(files, args.quick)


if __name__ == "__main__":
    main()
