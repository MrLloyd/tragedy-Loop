"""在 lean 下运行 python -B -X utf8 audit/joint/frontier/cut_cases.py。
仅重放离线原始整步，使用现有 Lean 4.19.0 同版模型及观察编译对象。
"""
import collections
import json
import os
import pathlib
import subprocess
import sys
import tempfile

here = pathlib.Path(__file__).resolve().parent
build = pathlib.Path(".lake/build")
os.environ["LEAN_PATH"] = str((build / "lib/lean").resolve())
source = here / "CutCases.lean"
out = here / "cuts.jsonl"
rsp = (build / "bin/protagonist.exe.rsp").read_text(encoding="utf8").splitlines()


def sample(cases):
    with tempfile.TemporaryDirectory(dir=build) as directory:
        d = pathlib.Path(directory)
        objects = []
        for path in [pathlib.Path("Protagonist/FrontierCut.lean"), source]:
            c = d / (path.stem + ".c")
            obj = c.with_suffix(".o")
            subprocess.run(["lean", "-c", c, path], check=True)
            subprocess.run(["leanc", "-O2", "-c", "-o", obj, c], check=True)
            objects.append(obj)
        link = d / "link.rsp"
        lines = [x for x in rsp if "Protagonist" not in x or "Observation.c.o" in x]
        link.write_text("\n".join(lines), encoding="utf8")
        exe = d / "CutCases.exe"
        subprocess.run(["leanc", "-o", exe, *objects, "@" + str(link)], check=True)
        return subprocess.check_output([exe, *cases]).decode("utf8").replace("\r\n","\n")


def verify():
    raw = sample(sys.argv[1:])
    stats = collections.Counter()
    for line in raw.splitlines():
        row = json.loads(line)
        if row[0] in ("三席错位", "银弹跨边"):
            stats[row[0]] += 1
            continue
        case, old, new, n, m, results = row
        assert 0 < n <= m and len(results) == 4
        for counts, groups, positions, chosen in results:
            assert n in positions and chosen == [2, max(positions)]
        stats[(old, new)] += 1
    print(stats)
    if not sys.argv[1:]:
        required = ["R", "L", "P", "A", "M", "K", "F", "D", "E", "J7", "V", "N", "W", "C", "R0"]
        missing = set(required) - {k[0] for k in stats if isinstance(k, tuple)}
        assert not missing, missing
        assert len(set(row[0].split("-")[0] for row in map(json.loads,raw.splitlines())
                       if row[0].split("-")[-1].isdigit())) == 9
        assert stats["三席错位"] and stats["A","K"] and stats["M","K"]
        assert stats["银弹跨边"] == 4 and stats["D","D"]
        assert any(k[1] == "T" for k in stats)
        out.write_bytes(raw.encode("utf8"))


if __name__ == "__main__":
    verify()
