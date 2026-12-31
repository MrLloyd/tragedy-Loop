"""只替换验收 main，逐个链接唯一主人公入口的正式对象。"""
import json
from pathlib import Path
from subprocess import run
import sys
from tempfile import TemporaryDirectory

from BoundedRun import BUILD, HERE, LEAN, snapshot, sha256

CASES = ("CastCases", "ReceiptCases", "ScheduleCases", "ReviewAccess", "ReviewRaw",
         "ModuleReplay", "LetterEntities", "ModuleMatrix")


def verify(name, output):
    main = HERE / (name + ".lean")
    path = output / (name + ".json")
    if name not in CASES or path.exists():
        raise ValueError(name)
    link = BUILD / "bin/protagonist.exe.rsp"
    lines = link.read_bytes().splitlines()
    if b"Protagonist" not in lines[0] or b"Main.c.o" not in lines[0]:
        raise ValueError("缺实际入口")

    def current():
        sources = [main, Path(__file__), HERE/"BoundedInputs.jsonl", LEAN/"audit/isolated.json",
                   HERE.parent/"frontier/silver.json", HERE.parent/"example.jsonl",
                   *sorted((HERE.parent/"fixtures").glob("*.json"))]
        return {**snapshot(lines), "输入": {f.relative_to(LEAN).as_posix():
                sha256(f.read_bytes()).hexdigest() for f in sources}}

    before = current()
    with TemporaryDirectory(dir=HERE, prefix="CheckConnection") as folder:
        tmp = Path(folder)
        rsp = tmp / "audit.rsp"
        rsp.write_bytes(b"\n".join(lines[1:]) + b"\n")
        src, exe = tmp/"check.c", tmp/"check.exe"
        run(["lake", "-f", "protagonist.toml", "env", "lean", "-c", src, main],
            cwd=LEAN, check=True)
        run(["leanc", "-O1", "-o", exe, src, "@"+str(rsp)], cwd=LEAN, check=True)
        rows = run([exe], cwd=LEAN, check=True, capture_output=True, encoding="utf8")
        if rows.stderr or not rows.stdout or lines != link.read_bytes().splitlines() or before != current():
            raise RuntimeError((name, rows.stderr, "空输出或对象变化"))
    with path.open("x", encoding="utf8", newline="\n") as f:
        json.dump({**before, "核验": rows.stdout.splitlines()}, f, ensure_ascii=False, indent=2)
        f.write("\n")
    print(name, len(rows.stdout.splitlines()), flush=True)


if __name__ == "__main__":
    dest = Path(sys.argv[1])
    dest.mkdir(exist_ok=True)
    for case in sys.argv[2:] or CASES:
        verify(case, dest)
