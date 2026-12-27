"""核对冻结件与交接表。绝不生成或刷新期望。"""
from collections import Counter
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import stat
import sys
from zipfile import ZipFile


BASE = Path(__file__).resolve().with_name("baseline")
ROOT = BASE.parents[3]
OLD = "openspec/changes/make-forward-model-executable/tasks.md"
NEW = "openspec/changes/unify-forward-rule-algebra/tasks.md"
VERSION = "09f840f55b04dd3bb9229cdd73c60c9b88af21d36939c7959067aef017d5a5e4"


def require(test, label):
    if not test:
        raise SystemExit("基线核对失败 " + label)


def digest(data):
    return sha256(data).hexdigest()


def text(data):
    return data.decode("utf-8-sig")


def ledger(z):
    def rows(name):
        return [s.split("\t") for s in text(z.read(f"lean/audit/{name}.tsv")).splitlines()]

    expected = {}
    for k, kind, *_ in rows("requirements"):
        if kind in {"计算", "引用", "常量", "常量字段"}:
            require(k not in expected, "要求重键 " + k)
            expected[k] = kind
    require(len(expected) == 2477, "旧来源大小")
    pointers = {}
    for table in ("bindings", "projections", "instances", "branches", "gaps"):
        for i, (k, field, *_) in enumerate(rows(table), 1):
            require(k not in pointers and k in expected, "去向 " + k)
            pointers[k] = ("已登记" if table != "gaps" else field, table, str(i))
    before, after = Counter(), Counter()
    for row in (BASE / "ledger.tsv").read_text("utf8").splitlines()[1:]:
        k, kind, old, new, table, line = row.split("\t")
        require(expected.pop(k, None) == kind, "来源 " + k)
        require(pointers.pop(k, None) == (new, table, line), "登记后 " + k)
        require(old == ("分支待核" if k == "WM/162.6" else new), "登记前 " + k)
        before[old] += 1
        after[new] += 1
    require(not expected and not pointers, "来源与登记差集")
    require((before["已登记"], before["分支待核"]) == (1735, 667), "勘误前")
    require((after["已登记"], after["分支待核"]) == (1736, 666), "勘误后")
    print("登记/待核", 1735, "/", 742, "→", 1736, "/", 741, "差项 WM/162.6")


def handoff(z):
    def tasks(s):
        return re.findall(r"^- \[([ x])\] (\d+\.\d+) ", s, re.M)

    old = tasks(text(z.read(OLD)))
    current = {k for _, k in tasks((ROOT / NEW).read_text("utf8"))}
    pending = {k for check, k in old if check == " "}
    require(len(old) == 39 and pending == {"7.1", "7.2", "7.4", "7.6", "8.3", "8.4"}, "旧任务")
    for row in (BASE / "handoff.tsv").read_text("utf8").splitlines()[1:]:
        k, ids, criterion = row.split("\t")
        require(k in pending and criterion and ids and set(ids.split()) <= current, "交接 " + k)
        pending.remove(k)
    require(not pending, "旧义务 " + str(pending))
    output = text(z.read("recheck.txt")).splitlines()
    require([s for s in output if s.startswith("missing ")] ==
            ["missing Forward.reachable_" + n for n in ("inv", "progress", "descent")], "全称缺口")
    require(output.count("exit 0") == 4, "四条复跑命令")
    print("原任务 33/39，六项交接完整，三项原全称定理仍缺")


def verify():
    require(digest((BASE / "version.json").read_bytes()) == VERSION, "版本表")
    version = json.loads((BASE / "version.json").read_bytes())
    members = version["文件"]
    archive = BASE / "locked.zip"
    require(digest(archive.read_bytes()) == version["只读副本SHA256"], "压缩包")
    if os.name == "nt":
        for p in (archive, BASE / "version.json", BASE / "ledger.tsv", BASE / "recheck.txt"):
            require(p.stat().st_file_attributes & stat.FILE_ATTRIBUTE_READONLY, "只读 " + p.name)
    with ZipFile(archive) as z:
        require(sorted(z.namelist()) == sorted(members), "文件清单")
        for name, expected in members.items():
            require(digest(z.read(name)) == expected, name)
        require((BASE / "recheck.txt").read_bytes() == z.read("recheck.txt"), "复跑记录")
        for p in (BASE / "lean").iterdir():
            require(p.read_bytes() == z.read("lean/" + p.name), p.name)

        def audit(name):
            return json.loads(z.read("lean/audit/" + name + ".json"))

        for name, expected in audit("sources").items():
            require(members[name] == expected, "来源 " + name)
        for name, expected in json.loads(z.read("verification/math-lock.json")).items():
            require(members["docs/math/" + name] == expected, "数学 " + name)
        corrections = {}
        for file in ("g6-diff", "wm-diff"):
            for name, (old, new) in audit(file).items():
                require(corrections.get(name, old) == old, "勘误衔接 " + name)
                corrections[name] = new
        for name, expected in corrections.items():
            require(members[name] == expected, "勘误 " + name)
        review = audit("review")
        for name, expected in review.items():
            if name.startswith("文件/"):
                require(members["lean/" + name[3:]] == expected, name)
        program = version["程序SHA256"]
        require(program == review["程序SHA256"] == audit("isolated")["binarySHA256"]
                == audit("comparison")["binarySHA256"], "程序与旧报告")
        require(program != audit("timing")["binarySHA256"] == version["候选计时版本SHA256"], "计时隔离")
        print(len(members), "个冻结文件一致，计时属旧产物，另行复测")
        ledger(z)
        handoff(z)
    if "--live" in sys.argv:
        differences = []
        for name, expected in {**members, version["程序路径"]: program}.items():
            if name == "recheck.txt":
                continue
            p = ROOT / name
            actual = digest(p.read_bytes()) if p.is_file() else "不存在"
            if actual != expected:
                differences.append(f"{name} {expected} → {actual}")
        require(not differences, "工作区与旧版本差异\n" + "\n".join(differences))


if __name__ == "__main__":
    verify()
