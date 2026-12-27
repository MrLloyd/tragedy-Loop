"""从冻结 364 条 F1 常量离线展开字面量。只生成 V 构造值及来源索引。"""
from collections import defaultdict
from hashlib import sha256
import json
from pathlib import Path
import re
import sys
from zipfile import ZipFile
from baseline_check import BASE, ROOT, require, verify


HEADER = """import Rules.CastingLayout

/-! 由 audit/algebra/casting_constants.py 展开，只有常量值。行号、ID 和字段见同目录 casting-index.tsv。 -/
namespace Rule.Constants
open Casting
set_option maxRecDepth 4096

def characterT := Ty.pair cardT (.pair (seqT areaT) (.pair (seqT areaT)
  (.pair (seqT (.key "属性")) (.pair (.opt .nat) (seqT (.pair .nat .bit))))))
def ruleRowT := Ty.pair scopeT (.pair ruleT (.pair .bit (.pair textT (seqT (.pair faceT .nat)))))
def identityT := Ty.pair scopeT (.pair (.key "身份号") (.pair roleT (.pair (.opt .nat) (seqT (.key "特性")))))
def incidentT := Ty.pair scopeT (.pair eventT textT)
def actionT := Ty.pair (.key "阵营") (.pair (.key "牌") (.pair .nat (.pair .bit (.key "牌组"))))
def actionsT := seqT actionT
def actorCardT := Ty.pair actorT cardT
def actorAreaT := Ty.pair actorT areaT
"""


def value(v):
    if isinstance(v, bool):
        return ".b " + str(v).lower()
    if isinstance(v, int):
        return ".n " + str(v)
    if isinstance(v, tuple):
        a, *rest = v
        b = rest[0] if len(rest) == 1 else tuple(rest)
        return f".pair ({value(a)}) ({value(b)})"
    return v


def key(sort, v):
    return f'.key "{sort}" ' + json.dumps(v, ensure_ascii=False)


def seq(ty, items):
    return f".many .seq ({ty}) [" + ", ".join(map(value, items)) + "]"


def keys(sort, items):
    return seq(f'.key "{sort}"', [key(sort, v) for v in items])


def slots(s):
    bits = re.findall(r"([^①②表里]+)([①②表里])", s)
    require(("".join(x + y for x, y in bits) or "∅") == s, "槽位 " + s)
    rows = [((key("身份", r), ".null roleT"), 1 + (mark == "②")) for r, mark in bits if mark in "①②"]
    pair = {mark: r for r, mark in bits if mark in "表里"}
    if pair:
        require(len(rows) + len(pair) == len(bits), "成对槽 " + s)
        rows.append(((key("身份", pair.get("表", "平民")), ".just (" + key("身份", pair.get("里", "平民")) + ")"), 1))
    return seq(".pair faceT .nat", rows)


def item(k, data, fields):
    scope, part = k.split(".")
    if scope == "K":
        name, start, banned, attrs, limit, abilities = data
        ability = [(int(x.rstrip("轮")), x.endswith("轮")) for x in abilities.split("、") if x != "∅"]
        return "characters", (key("卡", name), keys("区域", [] if start == "见特性" else start.split("/")),
            keys("区域", [] if banned == "无" else banned.split()), keys("属性", attrs.split()),
            ".null .nat" if limit == "X" else ".just (.n " + limit + ")", seq(".pair .nat .bit", ability))
    if scope in ("J", "H"):
        # G6 第25、26行。额外友好+1 没有份数和轮限字段，按表中缺省。单张希望另由 G6 回收式决定。
        group = "授予" if part in ("希望+1", "绝望+1") else "AHR" if k in ("J.友好+1", "H.不安+2") else "基础"
        require(fields.get("oncePerLoop") in ("是", "否") or k in ("J.友好+1", "H.希望+1"), k)
        return "actions", (key("阵营", scope), key("牌", part), int(fields.get("count", 1)),
            fields.get("oncePerLoop") == "是", key("牌组", group))
    m = key("模组", scope)
    if part.startswith("I"):
        name, cap, raw = data
        traits = re.findall("必定无视友好|傀儡无视友好|无视友好|不死", raw)
        require(("".join(traits) or "∅") == raw, k)
        return "identities", (m, key("身份号", k), key("身份", name),
            {"①": ".just (.n 1)", "②": ".just (.n 2)", "∞": ".null .nat"}[cap], keys("特性", traits))
    if part.startswith("E"):
        return "incidents", (m, key("事件", k), key("文本", data[0]))
    side, name, raw = data
    return "rules", (m, key("规则", k), side == "Y", key("文本", name), slots(raw))


def generate():
    verify()
    groups = defaultdict(list)
    actors = []
    with ZipFile(BASE / "locked.zip") as z:
        raw = z.read("lean/audit/requirements.tsv")
    for line in raw.decode("utf8").splitlines():
        k, kind, pos, encoded, src, expected = line.split("\t")
        if kind != "常量":
            continue
        data = (ROOT / src).read_bytes()
        require(sha256(data).hexdigest() == expected, "事实版本 " + k)
        uid, *rest = json.loads(encoded)
        row = json.loads(data)
        require(row["id"] == uid, k)
        table, v = item(k, rest, row["fields"])
        groups[table].append((k, value(v), (uid, pos, src, expected)))
        if table == "characters":
            actors.append((key("当事人", rest[0]), key("卡", rest[0])))
    require(sum(map(len, groups.values())) == 364, "目录大小")
    require(len(groups["incidents"]) == 93 and len(groups["actions"]) == 21, "事件或牌数")
    out = HEADER.splitlines() + [""]
    regions = ["医院", "神社", "都市", "学校"]
    modules = ["FS", "BTX", "BTX+", "MZ", "MC", "HSA", "WM", "AHR", "LL"]
    out.append("def boards : V := " + keys("区域", regions))
    out.append("def modules : V := " + keys("模组", modules))
    out.append("def seats : V := " + keys("席", ["J", "0", "1", "2"]))
    out.append("def actorCards : V := " + seq("actorCardT", actors))
    out.append("def actorAreas : V := " + seq("actorAreaT", [(key("当事人", a), key("区域", a)) for a in regions]))
    idx = ["键\t表\t下标\t源行\tID\t原文\t事实位置\tSHA256"]
    for name, ty in [("characters", "characterT"), ("rules", "ruleRowT"), ("identities", "identityT"),
                     ("incidents", "incidentT"), ("actions", "actionT")]:
        out.extend(["", f"def {name} : V := .many .seq {ty} ["])
        for i, (k, val, info) in enumerate(groups[name]):
            out.append("  " + val + ("," if i + 1 < len(groups[name]) else "]") + " -- " + k)
            idx.append("\t".join((k, name, str(i), str(len(out)), *info)))
        print(name, len(groups[name]))
    return "\n".join(out + ["", "end Rule.Constants", ""]), "\n".join(idx) + "\n"


if __name__ == "__main__":
    outputs = [ROOT / "lean/Rules/Constants.lean", Path(__file__).with_name("casting-index.tsv")]
    for path, source in zip(outputs, generate()):
        if sys.argv[1:] == ["--export"]:
            path.write_text(source, "utf8")
        require(path.read_text("utf8") == source, str(path))
