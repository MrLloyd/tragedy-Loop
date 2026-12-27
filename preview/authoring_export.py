"""在 lean 目录执行 python -B ../preview/authoring_export.py，需已构建 Rules.Protocol。"""
import json
from pathlib import Path
import subprocess

HOME = Path(__file__).resolve().parent
LEAN = HOME.parent / "lean"


def pile(rows):
    """按表里与整个来源袋分组展示。数量仅统计 F2.槽 实际输出的行。"""
    result = []
    for (front, back), sources in rows:
        group = [front if back is None else [front, back], sources]
        for pair in result:
            if pair[:2] == group:
                pair[2] += 1
                break
        else:
            result.append([*group, 1])
    return result


def pack(rows):
    first = next(rows)
    common = first["common"][0]
    cards = first["characters"]
    data = dict(common=common, boards=first["boards"],
                origins={c["name"]: c["origins"] for c in cards if c["name"] not in first["derived"]},
                copyOnly=[c["name"] for c in cards if c["copyOnly"]],
                ordinary=[c["name"] for c in cards if c["ordinary"]],
                modules={}, suggestions={}, presets={})
    for row in rows:
        m = row["module"]
        if "selected" in row:
            y, *xs = row["selected"]
            k = "|".join([y, *sorted(xs)])
            key = {a: row[a] for a in ("b","added") if row[a] is not None}
            data["suggestions"].setdefault(k, []).append([key,pile(row["slots"])])
        else:
            rules = {}
            for _, (name, (y, (title, lines))) in row["rules"]:
                desc = "、".join("/".join(s for s in face if s is not None) +
                                "×" + str(count) for face, count in lines)
                rules[name] = ["Y" if y else "X", title, desc or "无固定身份槽"]
            events = {k: v for _,(k,v) in row["events"]}
            names = [common] + [r for _,(_, (r,_)) in row["roles"]]
            data["modules"][m] = dict(rules=rules, events=events, roles=names)
    items = json.loads((LEAN/"audit/isolated.json").read_text("utf8"))["cases"][:17]
    for record in items:
        m,d,_ = record["case"]
        if d != 0:
            data["presets"][m] = [record["config"],record["inputs"]]
    assert len(data["modules"]) == 9 and data["modules"].keys() == data["presets"].keys()
    return data


def main():
    command = ["lake","env","lean","--run","../preview/authoring.lean"]
    raw = subprocess.check_output(command, cwd=LEAN, encoding="utf8")
    data = pack(map(json.loads, raw.splitlines()))
    text = json.dumps(data, ensure_ascii=False, separators=(",",":"))
    (HOME/"authoring.json").write_text(text + "\n", encoding="utf8")
    print("目录",len(data["modules"]),"规则组合",len(data["suggestions"]),
          "槽建议",sum(map(len,data["suggestions"].values())))


if __name__ == "__main__":
    main()
