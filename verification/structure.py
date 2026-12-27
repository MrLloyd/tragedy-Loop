"""审阅用对应表，按式号、行号、程序入口、引用链及测试双向查找。"""

import ast
import hashlib
import io
from zipfile import ZipFile
import sys
from pathlib import Path

from forward.bindings import PART, REF, route
from forward.tables import ACTIONS, DATA, K, title

from .catalog import EMPTY_ABILITY, ROOT, clauses, constants, inventory
from .checks import Evidence, audit

# 旧 Python 的 clauses.tsv 按旧数学稿行号寻址。实装当前稿的审阅见 lean/audit/algebra/verify.py。
def legacy_lines(name):
    raw = (ROOT / "lean/audit/algebra/baseline/locked.zip").read_bytes()
    if hashlib.sha256(raw).hexdigest() != "f3079db2d451e45982c00d8cb4a016937d222246587c29ce0e1b802efee63efc":
        raise ValueError("旧 Python 分句来源已改变")
    with ZipFile(io.BytesIO(raw)) as frozen:
        return frozen.read("docs/math/" + name + ".md").decode("utf-8-sig").splitlines()


# 每行第一项是共同入口，其余是分支展开所需的调用点。
FAMILIES = {
    "F1": (
        "values.Frozen values.Card config.Config tables.character",
        "values.values values.tables",
    ),
    "F2": (
        "config._validate config.slots config.assign config.fixed_roles config.calendar",
        "config.diagnostics config.copy config.slot_cap config.ll config.parameters",
    ),
    "F3": (
        "state.initial state.record state.prefix state.State.records",
        "state.initial state.record_lifetime",
    ),
    "F4": (
        "observe.observe observe.changes observe.public observe.project engine._consume",
        "observe.initial observe.batches frontiers.actual_flip",
    ),
    "F5": ("state.prefix engine.replay", "frontiers.exhaust state.record_lifetime"),
    "F7": ("values.monus values.choices values.freeze", "values.values"),
    "F8": (
        "engine.enabled engine.step engine.successors state.invariant engine.Domain.__contains__",
        "engine.negative engine.opening state.invalid_states",
    ),
    "F9": ("config._validate ending.branch", "config.opening ending.exit"),
    "G1": ("algebra.resolve algebra.features", "algebra.priority modules.ahr_r6"),
    "G2": (
        "algebra.move_options algebra.effective algebra.features algebra.role algebra.direction",
        "algebra.move algebra.follow algebra.counts",
    ),
    "G3": (
        "algebra.commit algebra.mortality algebra.amounts algebra.protected",
        "algebra.hospital algebra.protection algebra.counts frontiers.guard_twice",
    ),
    "G4": (
        "combine.step combine.batch combine.schedule combine.due phases.trigger combine.exit_step",
        "combine.batch combine.delays combine.cutoff interactions.wizard_return",
    ),
    "G5": (
        "opening.restore opening.forced opening.optional opening.step engine.execute",
        "actions.round paths.replay",
    ),
    "G6": (
        "actions.step actions.placing actions.counters actions.movement actions.deal actions.collect actions.cult",
        "actions.day actions.hope actions.bans frontiers.scope",
    ),
    "G7": (
        "optional.options optional.step friendly.authorized friendly.refusal friendly.menu friendly.step phases.forced",
        "interactions.refuse_and_retry cards.all frontiers.reselect",
    ),
    "G8": (
        "events.step events.hit events.passed events.event events.call events.effect_domain events.apply_effect",
        "modules.event_rows modules.mz interactions.call interactions.hunt",
    ),
    "G9": (
        "phases.step ending.step ending.questions ending.correct ending.prepare",
        "ending.q1 multiday.audit_q3 paths.replay",
    ),
    "G10": (
        "algebra.hospital algebra.mortality algebra.commit",
        "algebra.hospital frontiers.hospital_visible interactions.call",
    ),
    "G11": (
        "ending.branch ending.traitors ending.check_lock engine.execute",
        "ending.exit ending.ll_answer interactions.ll_lock",
    ),
    "G12": (
        "bindings.route combine.domains combine.joint combine.parts_messages events.valid_tuple",
        "combine.parameters multiday.audit_q3 frontiers.joint_event",
    ),
    "K1": (
        "friendly.effect config.assign opening.restore opening.step events.call",
        "cards.all actions.round config.copy",
    ),
    "K2": (
        "friendly.effect friendly.params phases.forced algebra.move_options",
        "cards.all algebra.follow frontiers.reselect",
    ),
    "K3": ("friendly.effect friendly.params", "cards.all cards.empty"),
    "K4": (
        "friendly.menu friendly.step phases.origins",
        "cards.all interactions.wizard_return frontiers.reselect",
    ),
    "K5": (
        "ending.questions ending.correct ending.prepare",
        "ending.q1 cards.derived frontiers.exhaust",
    ),
    "记法与共同证明": (
        "bindings.route phases.abilities",
        "modules.identity_rows modules.rule_rows modules.event_rows",
    ),
    "D": ("config._validate ending.branch", "config.opening ending.exit"),
    "Q1": ("ending.questions ending.prepare", "ending.q1 frontiers.exhaust"),
    "Q2": ("phases.curse phases.step", "interactions.curse"),
    "Q3": ("events.valid_tuple algebra.compatible", "multiday.audit_q3 algebra.move"),
    "+配": (
        "config.assign actions.deal ending.correct",
        "config.copy interactions.fragment ending.q1",
    ),
    "+答": ("ending.correct", "ending.q1 paths.replay"),
}
SPECIAL = {
    "FS": "ending.failures opening.forced",
    "BTX": "algebra.role opening.forced",
    "BTX+": "config.assign actions.deal ending.correct",
    "MZ": "algebra.role opening.forced_domains actions.targets events.call",
    "MC": "events.step phases.trigger",
    "HSA": "events.corpses phases.curse phases.forced",
    "WM": "friendly.step opening.restore ending.branch",
    "AHR": "friendly.completed phases.step algebra.role",
    "LL": "engine.execute ending.traitors ending.check_lock ending.step",
}

# 以本地式号定位独立特例。仅有槽、继承或特性的行仍有程序对应。
R = {
    "config.fixed_roles": "BTX.R1 BTX+.R1 MZ.R2 HSA.R5 HSA.R7 AHR.R9 LL.R1",
    "config._validate": "FS.R5 MZ.R9 WM.R11",
    "config.assign": "LL.R9",
    "algebra.role": "BTX.R8 MZ.R1 HSA.R1 AHR.R10",
    "algebra.effective": "LL.R2",
    "algebra.features": "AHR.R6 LL.R9",
    "opening.forced": "BTX.R6 MZ.R1 MZ.R11 MC.R12",
    "opening.restore": "WM.R11",
    "opening.optional": "HSA.R3 HSA.R12",
    "events.hit": "MZ.R9 MC.R3",
    "actions.deal": "BTX+.R13",
    "actions.movement": "MZ.R7",
    "optional.ordinary": "FS.R6 MZ.R6 HSA.R3 HSA.R9 AHR.R12 LL.R2 LL.R4",
    "phases.abilities": "WM.R10",
    "ending.failures": "FS.R1 FS.R2 BTX.R1 BTX.R2 BTX.R3 BTX.R4 MZ.R2 MZ.R3 MZ.R8 MC.R1 MC.R2 MC.R5 MC.R10 WM.R1 WM.R3 WM.R4 WM.R5 WM.R11 AHR.R1 AHR.R3 AHR.R4 AHR.R5 LL.R1 LL.R4",
    "ending.traitors": "LL.R5 LL.R8 LL.R10 LL.R11",
    "ending.check_lock": "LL.R10 LL.R11",
}
I = {
    "phases.abilities": "不安定因子 无面者 深潜者 怪杰",
    "phases.forced": "杀人狂 心理医生 投毒者 丧尸 胆小鬼 鬼魂 目击者 魔笛手",
    "phases.trigger": "关键人物 心上人 求爱者 魔术师 愚者 深潜者 布道者 密钥 网络名流",
    "optional.ordinary": "主谋 传谣人 杀手 时间旅者 求爱者 忍者 魔术师 偏执狂 丧尸 吸血鬼 梦魇 狼人 祭品 叙述者 布道者 次元旅者 童谣 魔笛手",
    "actions.deal": "因果残片 叙述者",
    "actions.targets": "狼人 预言家",
    "actions.cult": "邪教徒",
    "actions.counters": "时间旅者 次元旅者",
    "friendly.completed": "巫师 提线木偶 爱丽丝 童谣 密钥 网络名流",
    "friendly.domain": "忍者",
    "ending.failures": "亲友 巫师 爱丽丝",
    "events.hit": "强迫症 预言家 侦探 监视者 祭品",
    "events.event_zone": "双胞胎",
    "opening.forced": "亲友",
    "algebra.features": "纸老虎",
}
SLOT_ONLY = set(
    "FS.R3 FS.R4 BTX.R5 BTX.R7 BTX.R9 BTX.R10 BTX.R12 MZ.R5 MZ.R10 MZ.R12 MC.R4 MC.R6 MC.R7 MC.R8 MC.R9 MC.R11 HSA.R2 HSA.R4 HSA.R6 HSA.R8 HSA.R10 HSA.R11 WM.R6 WM.R7 WM.R8 WM.R12 AHR.R2 AHR.R7 AHR.R8 LL.R6".split()
)


def test_ids():
    ids = set()
    for path in (ROOT / "tests").glob("test_*.py"):
        for cls in ast.parse(path.read_text("utf8")).body:
            if isinstance(cls, ast.ClassDef):
                for method in cls.body:
                    if isinstance(method, ast.FunctionDef) and method.name.startswith("test_"):
                        ids.add(path.stem[5:] + "." + method.name[5:])
    return ids


def programs():
    return {p.stem: p.read_text("utf8") for p in (ROOT / "forward").glob("*.py")}


def scan(files):
    symbols = {}
    errors = {}
    allowed = {
        "n": {"algebra.commit"},
        "dead": {"algebra.commit"},
        "winner": {"combine.finish"},
        "lock": {"ending.check_lock"},
        "x": {"algebra.commit", "events.step", "friendly.step", "opening.restore"},
        "loc": {"algebra.commit", "opening.restore", "opening.step", "ending.prepare"},
        "zone": {
            "actions.deal",
            "actions.step",
            "actions.collect",
            "algebra.commit",
            "opening.restore",
            "ending.prepare",
        },
        "ex": {"engine.execute", "algebra.commit", "opening.restore", "ending.prepare"},
        "role": {"opening.restore"},
    }
    for module, source in files.items():
        tree = ast.parse(source)
        for node in tree.body:
            nested = isinstance(node, ast.ClassDef)
            if nested:
                symbols[module + "." + node.name] = node.lineno
            for f in node.body if nested else [node]:
                if not isinstance(f, ast.FunctionDef):
                    continue
                key = module + "." + (node.name + "." if nested else "") + f.name
                body = [
                    e
                    for e in f.body
                    if not (isinstance(e, ast.Expr) and isinstance(e.value, ast.Constant))
                ]
                if not body or all(
                    isinstance(e, (ast.Pass, ast.Raise))
                    or isinstance(e, ast.Return)
                    and (e.value is None or isinstance(e.value, ast.Constant))
                    for e in body
                ):
                    if key not in {"values.Frozen.__setattr__", "values.Frozen.__delattr__"}:
                        errors[key] = "占位"
                symbols[key] = f.lineno
                for call in ast.walk(f):
                    if not isinstance(call, ast.Call):
                        continue
                    fn = ast.unparse(call.func).split(".")[-1]
                    if fn == "commit" and key != "combine.step":
                        errors[key] = "绕过提交帧"
                    if fn == "replace":
                        for kw in call.keywords:
                            if kw.arg in allowed and key not in allowed[kw.arg]:
                                errors[key] = "越权写入 " + kw.arg
    return symbols, errors


WITNESSES = {
    "phases.forced": ("partitions.forced", "edges.followups"),
    "phases.trigger": ("partitions.preachers", "edges.followups"),
    "phases.step": ("partitions.preachers", "interactions.curse", "edges.event_edges"),
    "actions.cult": ("edges.misc",),
    "actions.deal": ("interactions.fragment", "partitions.optional"),
    "optional.ordinary": ("partitions.optional", "partitions.forced"),
    "friendly.effect": ("edges.cards", "partitions.opening"),
    "friendly.completed": ("edges.followups", "interactions.ahr", "interactions.wizard_return"),
    "friendly.domain": ("edges.cards", "frontiers.reselect"),
    "events.hit": ("partitions.thresholds", "edges.mc"),
    "events.apply_effect": (
        "edges.event_edges",
        "interactions.wm",
        "interactions.hunt",
        "partitions.virtual",
    ),
    "opening.forced": ("edges.misc", "partitions.opening"),
    "algebra.move_options": ("partitions.multi_follow", "edges.misc"),
    "algebra.features": ("partitions.ll", "modules.ahr_r6"),
    "observe.changes": ("observe.simultaneous",),
    "ending.check_lock": ("partitions.ll", "interactions.ll_lock"),
    "ending.failures": ("modules.fs", "paths.replay"),
}


SUPPORT = {
    "F1": "config.Config.entities config.Config.module config.Config.roster tables.candidates tables.title tables.Character tables.Action tables.action values.Key values.Card.__post_init__",
    "F2": "config.check config.require config.natural config.validate config.Invalid config.Invalid.__init__",
    "F3": "state.Board state.Board.count state.Board.live state.Control state.Edge state.Frame state.History state.Position state.Snapshot state.State state.State.completions state.State.freeze_board state.State.snapshot state.Task state.initialize",
    "F4": "observe.Message observe.coalesce observe.private_parts engine.Label engine.Label.__post_init__ engine.pick engine.draw engine.discussion",
    "F7": "values.Frozen.__delattr__ values.Frozen.__getitem__ values.Frozen.__hash__ values.Frozen.__init__ values.Frozen.__iter__ values.Frozen.__len__ values.Frozen.__repr__ values.Frozen.__setattr__ values.Frozen.override",
    "F8": "engine.Domain engine.Domain.__iter__ engine.Illegal engine.Result engine.Unimplemented engine.Update engine.auto engine.choice engine.outcome engine.phase_domain engine.phase_step engine.same_value",
    "G1": "algebra.Clause algebra.Conflict",
    "G2": "algebra.Move",
    "G3": "algebra.Request algebra.Batch",
    "G4": "combine.call combine.domain combine.finish combine.options combine.substitute engine.advance engine.trigger engine.check_lock phases.enter",
    "G5": "engine.enter_discussion opening.domain opening.next_ex",
    "G6": "actions.affecting actions.domain actions.faces",
    "G7": "friendly.Use friendly.completion friendly.declaration friendly.targets friendly.threshold friendly.unused optional.Option optional.domain phases.domain phases.forced_step phases.preacher",
    "G8": "events.Event events.domain events.part_name events.proxy_parts",
    "G9": "ending.c_answers phases.curse_choices",
    "G12": "bindings.bindings bindings.common bindings.effect_name combine.Parameter combine.bind",
}

POINTS = {
    "actions": "减少 回收 增加 放置 方向 翻开 邪教徒",
    "combine": "公告 完成后 延迟 提交 来源尾 步骤尾 随后",
    "opening": "复原 日初 登场 轮初任意 轮初强制",
    "ending": "C推理 决战准备 分流 判题 快照 答题 轮末 轮末取舍",
    "events": "事件 事件位置 事件尾 效果 现象 进入交替",
    "phases": "交替 取下 可移动世界 密钥揭示 密钥时限 尸密判定 布道者 日末出口 日末前置 阶段强制",
    "friendly": "代用 公开X 友好尾 友好执行 复活选择 巫师 忍者 拒绝 调槽 转附",
    "optional": "任意",
}


def entries():
    out = {}

    def link(key, symbols, tests, requires=()):
        if key in out:
            raise ValueError("重复映射", key)
        extra = set()
        for name in symbols.split():
            extra.update(WITNESSES.get(name, ()))
        if key in ("BTX+.I9", "BTX.I8", "FS.I6"):
            extra.add("structure.real")
        out[key] = Evidence(
            symbols, tuple(sorted(set(tests.split()) | extra)), REF.get(key), tuple(requires)
        )

    for key, (symbols, cases) in FAMILIES.items():
        deps = {
            "G10": ("G3",),
            "G3": ("G2",),
            "G4": ("G3",),
            "F3": ("F2",),
            "+答": ("+配",),
            "G6": ("G3",),
            "G8": ("G4", "G10"),
            "G11": ("G9",),
        }.get(key, ())
        link(key, (symbols + " " + SUPPORT.get(key, "")).strip(), cases, deps)
    for key, symbols in SPECIAL.items():
        link(
            key, symbols, "modules.rule_rows modules.identity_rows modules.event_rows paths.replay"
        )
    for key in DATA:
        m, local = key.split(".")
        if m == "K":
            symbols = (
                "friendly.params friendly.effect"
                if K[local].abilities
                else {
                    "临时工": "opening.step phases.forced",
                    "御神木": "phases.forced optional.ordinary",
                    "黑猫": "opening.forced events.event",
                    "住院患者": "algebra.move_options",
                }[local]
            )
            link(key, symbols, "cards.all cards.empty", ("G7",))
            for i in range(len(K[local].abilities)):
                link(f"{key}/能力{i + 1}", symbols, "cards.all", (key,))
        elif key in ACTIONS:
            link(
                key,
                "actions.deal actions.collect "
                + ("actions.movement" if "移动" in key else "actions.counters"),
                "actions.day actions.bans actions.hope frontiers.scope",
                ("G6",),
            )
        elif local[0] == "E":
            link(
                key,
                "events.hit events.options events.apply_effect"
                + (" events.isolation" if key == "HSA.E4" else ""),
                "modules.event_rows"
                + (" multiday.audit_q3 multiday.large_isolation" if key == "HSA.E4" else ""),
                ("G8",),
            )
        else:
            is_rule = local[0] == "R"
            primary = "tables.contributions" if is_rule else "tables.traits"
            targets = route(key)
            extra = [
                sym
                for sym, group in (R if is_rule else I).items()
                if any((item if is_rule else title(item)) in group.split() for item in targets)
            ]
            if not extra and key not in EMPTY_ABILITY and targets[-1] not in SLOT_ONLY:
                raise ValueError("无额外效果依据", key)
            link(
                key,
                " ".join([primary, *extra]),
                "modules.rule_rows" if is_rule else "modules.identity_rows",
                ("F2",) if is_rule else ("G2",),
            )
    # 逐节审阅的条款坐标独立保存在清单，禁止由待核版本反向补齐。
    for row in Path(__file__).with_name("clauses.tsv").read_text("utf8").splitlines():
        section, positions, syms, tests = row.split("\t")
        for token in positions.split():
            line, count = map(int, token.split("."))
            for i in range(1, count + 1):
                link(f"{section}/{line}.{i}", syms, tests, (section,))
    return out


def guards(files):
    """把语法条件定位到所属入口。列表受审阅版本控制，验证时不反写。"""
    for module, source in sorted(files.items()):
        tree = ast.parse(source)
        for item in tree.body:
            prefix = module + "."
            scope = [item]
            if isinstance(item, ast.ClassDef):
                prefix += item.name + "."
                scope = item.body
            for func in scope:
                if not isinstance(func, ast.FunctionDef):
                    continue
                results = []
                for node in ast.walk(func):
                    if isinstance(node, (ast.If, ast.IfExp, ast.While)):
                        results.append((node.lineno, ast.unparse(node.test)))
                    elif isinstance(node, ast.match_case):
                        guard = " if " + ast.unparse(node.guard) if node.guard else ""
                        results.append(
                            (node.pattern.lineno, "case " + ast.unparse(node.pattern) + guard)
                        )
                    elif isinstance(node, ast.comprehension):
                        results.extend((g.lineno, ast.unparse(g)) for g in node.ifs)
                for i, (line, condition) in enumerate(sorted(results), 1):
                    yield f"{prefix}{func.name}/{i}", (line, condition)


def validate(items=None, files=None):
    items = entries() if items is None else items
    files = files or programs()
    symbols, errors = scan(files)
    conditions = dict(guards(files))
    reviewed = dict(
        row.split("\t", 1)
        for row in Path(__file__).with_name("guards.tsv").read_text("utf8").splitlines()
    )
    for key in conditions.keys() | reviewed.keys():
        if key not in conditions or reviewed.get(key) != conditions[key][1]:
            errors[key] = "条件缺失、新增或改变"
    expected = inventory(legacy_lines) | {"+答"}
    rows = constants()
    for k, value in rows.items():
        if k.startswith("K.") and value[-1] != "∅":
            expected.update(f"{k}/能力{i + 1}" for i, _ in enumerate(value[-1].split("、")))
    good = {
        x.symbol for x in items.values() if x.symbol and all(s in symbols for s in x.symbol.split())
    }
    errors.update(audit(expected, items, good, test_ids()))
    for sym in symbols.keys() - {s for x in items.values() for s in x.symbol.split()}:
        errors.setdefault(sym, "无定义对照")
    from importlib import import_module

    used = set("选队长 轮前 手下初区 字母 商议 开始放置".split())
    for m, points in POINTS.items():
        pcs = import_module("forward." + m).PCS
        if pcs != set(points.split()) or used & pcs:
            errors[m] = "控制点缺失、多余或重叠"
        used.update(pcs)
    if set(DATA) != set(rows) or any(tuple(row) != DATA[k] for k, row in rows.items()):
        errors["常量"] = "来源或固定编号不一致"
    return errors


def main():
    items = entries()
    errors = validate(items)
    if errors:
        raise SystemExit(str(errors))
    symbols, _ = scan(programs())
    text = dict(clauses(legacy_lines))
    queries = sys.argv[1:]
    if not queries:
        print(
            f"旧 Python 结构清单（封存数学稿） {len(items)} 项，共式 {len(REF)} 条，子句 {len(text)} 项，符号、测试引用与写入检查通过"
        )
        return
    conditions = dict(guards(programs()))
    for query in queries:
        if query in conditions:
            print(query, *conditions[query])
            query = query.split("/")[0]
        found = False
        for k, v in items.items():
            if (
                query not in (k, *v.symbol.split(), *v.tests)
                and query != v.binding
                and query != str(DATA.get(k, (0, None))[1])
            ):
                continue
            found = True
            print(k, "→".join(route(k)) if k in DATA else "", PART.get(k, ""))
            if k in DATA:
                print("常量或来源行", DATA[k][0], "来源 ID", DATA[k][1], "条目", title(k))
                if k in EMPTY_ABILITY:
                    print("额外能力已核空，仍检查特性")
                if route(k)[-1] in SLOT_ONLY:
                    print("仅槽，仍检查制作约束")
            if k in text:
                print(text[k])
            print(
                " ".join(f"forward/{x.split('.')[0]}.py#{symbols[x]} {x}" for x in v.symbol.split())
            )
            print("验证", *v.tests, "依赖", *v.requires)
        if not found:
            raise SystemExit("未登记 " + query)


if __name__ == "__main__":
    main()
