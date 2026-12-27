"""只给旧程序建立迁移目录，不能用于新表达的语义覆盖认证。"""
from collections import defaultdict
import re
import sys
from zipfile import ZipFile

from baseline_check import BASE, ROOT, NEW, require, text, verify


DECL = re.compile(r"^(?:private )?(?:def|abbrev|inductive|structure|instance) (\S+)")
SITES = {
    "续点": r"\.(auto|pick|grid|power|draw)\b|\b(choose|joint|frames|onCommit|run)\b",
    "参数函数": r"\b(options|opts|sharedMoves|sliceBy)\b|\((f|run|atIndex|onCommit|dest) : .*?→",
    "记录读写": r"\.(past|times|schedule|record|write|batch|push|submitParts)\b|\b(Job|writes|payload|takeDue)\b",
    "名称与分派": r'"[^"]+"|\bmatch\b|^\s*\| ',
    "顺序或优化": r"\.head[D?]|\.getD|\.find\?|\.lookup|\.mergeSort|\.eraseDups|\b(immediate|sharedMoves|sliceBy|digitWord)\b",
}


def route():
    goals = set(re.findall(r"^- \[.\] (\d+\.\d+) ", (ROOT / NEW).read_text("utf8"), re.M))
    mapping = defaultdict(dict)
    for i, row in enumerate((BASE / "routes.tsv").read_text("utf8").splitlines()[1:], 2):
        file, start, layer, note, goal = row.split("\t")
        require(goal in goals and layer in {"通用", "数据", "传输", "表达", "证明", "投影"} and note,
                f"去向表第 {i} 行")
        require(int(start) not in mapping[file], f"重复起点 {file}:{start}")
        mapping[file][int(start)] = i
    declarations, sites, used = [], [], set()
    with ZipFile(BASE / "locked.zip") as z:
        for path in sorted(z.namelist()):
            if not (path in ("lean/Main.lean", "lean/Adapter.lean") or path.startswith("lean/Model/")):
                continue
            file = path.rsplit("/", 1)[1].removesuffix(".lean")
            route_number = None
            for n, line in enumerate(text(z.read(path)).splitlines(), 1):
                if n in mapping[file]:
                    require(DECL.match(line), f"非声明 {path}:{n}")
                    route_number = mapping[file][n]
                    used.add(route_number)
                if m := DECL.match(line):
                    require(route_number, f"未列去向 {path}:{n}")
                    name = m[1] if m[1] != ":" else line.split(" where")[0]
                    declarations.append((path, n, name, route_number))
                if not route_number or file == "Tables" or line.strip().startswith(("--", "/-")):
                    continue
                tags = [tag for tag, expr in SITES.items() if re.search(expr, line)]
                if tags:
                    sites.append((path, n, name, route_number, "、".join(tags)))
    require(len(used) == sum(map(len, mapping.values())), "去向表有悬空行")
    refs = ["\t".join(map(str, r)) for r in declarations + sites]
    refs.insert(0, "冻结路径\t行号\t所属声明\t去向表行号\t定位标签（声明行留空）")
    rows = [row if row.count("\t") == 4 else row + "\t" for row in refs]
    return "\n".join(rows) + "\n", len(declarations), len(sites), len(used)


if __name__ == "__main__":
    verify()
    expected, count, sites, groups = route()
    output = BASE / "locations.tsv"
    if sys.argv[1:] == ["--export"]:
        output.write_text(expected, "utf8")
    require(output.read_text("utf8") == expected, "迁移位置漂移")
    print("迁移定位", count, "个旧声明，另有", sites, "个审阅位置，共", groups, "组去向")
