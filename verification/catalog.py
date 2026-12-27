"""从已锁定的正式定义建立期望清单。运行时只读导出的常量。"""

import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
MATH = ROOT / "docs/math"
DATA = ROOT / "forward/constants.json"
ITEM = re.compile(r"([A-Z]+\+?)\.([RIE])(\d+)$")
MODULES = ("FS", "BTX", "BTX+", "MZ", "MC", "HSA", "WM", "AHR", "LL")


def lines(name):
    return (MATH / (name + ".md")).read_text("utf8").splitlines()


def rows(name):
    for n, line in enumerate(lines(name), 1):
        if line.startswith("|"):
            yield n, line[1:-1].split("|")


def constants():
    result = {}
    for n, row in rows("foundation/constants"):
        if ITEM.fullmatch(row[0]):
            result[row[0]] = [n, *row[1:]]
        elif re.fullmatch("[0-9a-f]{16}", row[1]):
            result["K." + row[0]] = [n, row[1], row[0], *row[2:]]
    found = set()
    for _, (key, name, ref, *_) in rows("coverage/catalog"):
        if not ITEM.fullmatch(key):
            continue
        record = result[key]
        if key in found or name != record[1 + (".R" in key)]:
            raise ValueError(key)
        found.add(key)
        record.insert(1, re.search(r"\[([0-9a-f]{16})\]", ref)[1])
    if found != {k for k in result if ITEM.fullmatch(k)}:
        raise ValueError("常量与条款集合不一致")
    for n, row in rows("coverage/sources"):
        if "/data/actions/" in row[2]:
            name, owner, ref = row[:3]
            side = "J" if owner.startswith("剧作家") else "H"
            result[f"{side}.{name}"] = [n, ref[1:17], name]
    return result


def export():
    entries = constants()
    body = ",\n".join(
        f'  "{key}": {json.dumps(value, ensure_ascii=False)}' for key, value in entries.items()
    )
    DATA.write_text("{\n" + body + "\n}\n", "utf8")


def lookup(query):
    """按式号、标题、来源 ID 反查，保留多配置同名项。"""
    for key, record in constants().items():
        if query in (key, record[1], record[2 + (".R" in key)]):
            yield key, record


def references():
    """【调用式】到【被引分句所属式】。仅引用条目指定部分。"""
    refs = {}

    def bind(module, kind, indices, targets):
        for i, target in zip(indices, targets.split(), strict=True):
            m, j = target.split(".")
            refs[f"{module}.{kind}{i}"] = f"{m}.{kind}{j}"

    bind("BTX", "R", [11], "FS.6")
    bind("BTX", "I", [2, 3, 4, 5, 8, 9, 11], "FS.1 FS.2 FS.3 FS.4 FS.6 FS.7 FS.8")
    bind("BTX", "E", [1, 2, 3, 4, 5, 7, 8], "FS.1 FS.2 FS.3 FS.4 FS.5 FS.6 FS.7")
    bind("BTX+", "R", range(1, 13), " ".join(f"BTX.{n}" for n in range(1, 13)))
    bind("BTX+", "I", [*range(1, 6), *range(7, 14)], " ".join(f"BTX.{n}" for n in range(1, 13)))
    bind("BTX+", "E", [1, 2, 3, 5, 7, 8, 9, 10, 11], " ".join(f"BTX.{n}" for n in range(1, 10)))
    bind("MZ", "R", [4], "BTX.4")
    bind("MZ", "I", [1, 2, 3, 4, 5, 8, 10], "BTX.1 BTX.2 BTX.3 BTX.4 BTX.5 FS.6 FS.8")
    bind("MZ", "E", [1, 4, 5, 8, 10], "FS.1 FS.2 FS.3 FS.5 FS.6")
    bind("MC", "I", [1, 2, 3, 6, 8, 12, 13], "FS.1 FS.2 FS.3 FS.4 MZ.6 FS.6 FS.7")
    bind("MC", "E", [1, 2, 4, 9, 10], "MZ.1 MZ.2 MZ.4 MZ.8 MZ.10")
    bind("HSA", "I", [2, 3, 4, 5, 6, 8, 13], "FS.3 FS.4 FS.7 BTX.6 FS.6 BTX.10 BTX.12")
    bind("HSA", "E", [1, 3, 11], "FS.1 FS.3 BTX.9")
    bind("WM", "R", [2, 9], "BTX.2 FS.6")
    bind(
        "WM", "I", [1, 2, 3, 6, 7, 8, 9, 12, 13], "FS.3 MC.5 FS.4 BTX.7 FS.6 MZ.9 FS.1 FS.8 BTX.12"
    )
    bind("WM", "E", [1, 2, 4, 6, 9, 10], "FS.1 FS.2 FS.3 MZ.6 HSA.10 BTX.9")
    bind("AHR", "R", [11], "BTX+.13")
    bind("AHR", "I", [1, 2, 3, 5, 7, 9], "FS.1 FS.3 FS.4 BTX+.6 MZ.6 FS.6")
    bind("AHR", "E", [1, 2, 8], "FS.6 FS.2 BTX+.6")
    bind("LL", "R", [3, 7, 12], "BTX.2 MZ.6 BTX+.13")
    bind("LL", "I", [1, 2, 3, 4, 5, 8, 9, 12], "BTX.1 FS.1 FS.3 FS.4 BTX+.6 FS.6 FS.7 BTX.12")
    bind(
        "LL",
        "E",
        [1, 3, 4, 5, 6, 7, 8, 9, 10],
        "FS.1 FS.2 FS.3 BTX+.4 FS.4 BTX+.6 MZ.9 FS.6 AHR.10",
    )
    return refs


# 以原文件行号和子句号定位分支，保留原式以供人工检查条件边界。
def clauses(read=lines):
    for file in (
        "foundation/config",
        "foundation/state",
        "forward/algebra",
        "forward/flow",
        "forward/cards",
        "forward/modules",
    ):
        section = None
        for n, line in enumerate(read(file), 1):
            if line.startswith("## "):
                section = line.split()[1]
            if not section or not line.strip() or line.startswith(("#", "V(", "**V(", "|---")):
                continue
            for i, part in enumerate(re.split("[；。]", line), 1):
                if part.strip(" |"):
                    yield f"{section}/{n}.{i}", (file, n, part)


EMPTY_ABILITY = frozenset(
    {"FS.I5", "BTX.I12", "BTX+.I13", "MZ.I12", "HSA.I13", "WM.I13", "LL.I12", "MZ.I9", "WM.I8"}
)
RULINGS = {
    "D": ("F9", "G11"),
    "Q1": ("G9", "K5"),
    "Q2": ("HSA", "G4"),
    "Q3": ("G2", "G4", "G8"),
    "+配": ("F2", "BTX+.I6", "G9"),
}


def inventory(read=lines):
    base = set(constants()) | RULINGS.keys()
    for key, _ in clauses(read):
        base.update((key, key.split("/")[0]))
    return base
