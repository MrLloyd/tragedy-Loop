"""仅转录 coverage/inputs.md 的制作输入。"""

from forward.tables import K, title


def make(m, rules, roles, events=None, extras=None, sources=None, loops=1, days=1, d=0, alias=None):
    events = events or {}
    public = {
        "m": m,
        "seats": 4,
        "talk": 0,
        "special": "",
        "loops": loops,
        "days": days,
        "calendar": {
            day: ((alias or {}).get(day, title(code)), "") for day, (code, actor) in events.items()
        },
    }
    if m != "LL":
        public["d"] = d
    roster = list(roles)
    private = {
        "title": m,
        "roster": roster,
        "roles": {k: v for k, v in roles.items() if k != "模仿犯"},
        "y": f"{m}.R{rules[0]}",
        "x": [f"{m}.R{i}" for i in rules[1:]],
        "events": {day: (code, a, "") for day, (code, a) in events.items()},
        "extras": extras or {},
        "sources": sources or {},
        "origins": {k: next(iter(K[k].origins), None) for k in roster},
    }
    return {"pub": public, "sec": private}


ROWS = {
    "FS": (2, (1, 5), "医2 职1 男3 女0", 5, "医"),
    "BTX": (2, (2, 6, 11), "医12 职4 女0", 2, "医"),
    "BTX+": (2, (2, 6, 11), "医13 职4 女0", 2, "医"),
    "MZ": (1, (2, 6, 7), "医7 职1 男4 女13", 3, "医"),
    "MC": (2, (5, 7, 9), "医10 职1 男2 女2 班12", 4, "医"),
    "HSA": (1, (3, 7, 12), "班3 职12 男2 女13 医10", 8, "班"),
    "WM": (2, (4, 8, 9), "医3 女12 刑9 职4 巫5 男1", 2, "医"),
    "AHR": (2, (4, 7, 9), "医7/3 职8 刑8 巫4 护3/1 男2/9 女11", 6, "医"),
    "LL": (1, (3, 8, 12), "医7 职12 男2 女10 班6 刑3", 3, "医"),
}
NAMES = dict(
    zip("医职男女班刑巫护", "医生 职员 男学生 女学生 班长 刑警 巫女 护士".split(), strict=True)
)


def example(m="FS", d=0):
    loops, rules, assignments, e, actor = ROWS[m]
    roles = {}
    for item in assignments.split():
        parts = tuple(title(f"{m}.I{i}") if i != "0" else "平民" for i in item[1:].split("/"))
        roles[NAMES[item[0]]] = parts[0] if len(parts) == 1 else parts
    sources = {
        "MC": {"男学生": (("MC.R7", 1),), "女学生": (("MC.R9", 1),)},
        "AHR": {"职员": (("AHR.R4", 1),), "刑警": (("AHR.R7", 1),)},
    }.get(m)
    extras = {"FS": {"b": 0}, "BTX+": {"t": "女学生"}}.get(m)
    return make(
        m,
        rules,
        roles,
        {1: (f"{m}.E{e}", NAMES[actor])},
        extras,
        sources,
        loops,
        d=d,
        alias={1: "自杀"} if m == "MZ" else None,
    )


# 按输入表的声明字符串录入，独立于引擎的制作身份和答案函数。
ANSWERS = {
    "FS": "医亲友 职主谋 男传谣人 女平民",
    "BTX": "医魔女 职传谣人 女平民",
    "BTX+": "医魔女 职传谣人 女平民",
    "MZ": "医忍者 职不安定因子 男传谣人 女魔术师",
    "MC": "医愚者 职主谋 男亲友 女亲友 班杀人狂",
    "HSA": "班关键人物 职鬼魂 男传谣人 女魔女 医纸老虎",
    "WM": "医关键人物 女邪教徒 刑深潜者 职巫师 巫无面者 男传谣人",
    "AHR": "医强迫症/关键人物 职提线木偶 刑提线木偶 巫叙述者 护关键人物/主谋 男传谣人/杀人狂 女爱丽丝",
    "LL": "医怪杰 职魔女 男主谋 女监视者 班密钥 刑传谣人",
}


def paths():
    for m in ROWS:
        for d in (None,) if m == "LL" else (0, 1):
            yield m, d, False
    yield "BTX", 1, True
    yield "LL", None, True


def play(s, alternate=False):
    from forward.friendly import Use
    from forward.values import Card, Frozen, J

    m = s.c.module
    pc = s.q.stack[0].pc
    l = s.p.loop
    actor = NAMES[ROWS[m][-1]]
    match pc:
        case "选队长":
            return 0
        case "商议":
            return "未一致"
        case "字母":
            return tuple("ABC")
        case "轮初任意":
            if m == "HSA" and not s.completions("阶段", J, "HSA.R3", 1):
                return ("HSA.R3", "都市")
            return "结束"
        case "日初":
            return "放弃"
        case "放置":
            if s.p.phase == 2:
                return Frozen(
                    {
                        Card(J, "不安+1"): actor,
                        Card(J, "密谋+2"): "医院",
                        Card(J, "横向移动"): "神社",
                    }
                )
            i = s.q.stack[0].args[0]
            special = m in ("BTX", "BTX+") or m == "WM" and l == 1
            kind, z = [
                ("不安+1", actor),
                ("友好+1", "神社"),
                ("友好+2", "女学生") if special else ("友好+1", "学校"),
            ][i]
            return Frozen({Card((s.p.leader + i) % 3, kind): z})
        case "邪教徒":
            return (("女学生", None, frozenset()),)
        case "任意":
            if (
                m == "WM"
                and l == 1
                and s.p.phase == 6
                and not any(r[0] == "拒绝" for r in s.records("日"))
            ):
                return Use("女学生", 1, ("男学生",))
            return "结束"
        case "拒绝":
            return True
        case "日末前置":
            return ((1, "职员"),)
        case "C推理":
            return Frozen({1: "医生" if alternate else "男学生"})
        case "答题":
            if m == "BTX" and alternate:
                return (("医生", "单"), "平民")
            for value in ANSWERS[m].split():
                roles = value[1:].split("/")
                for side, r in zip(("表", "里") if len(roles) > 1 else ("单",), roles):
                    key = NAMES[value[0]], side
                    if key not in s.h.answered:
                        return key, r
    raise ValueError(m, l, pc)


def run_path(m, d, alternate=False):
    from forward.engine import AUTO, draw, enabled, initialize, pick, step

    s = initialize(example(m, d))
    while not s.q.winner:
        domain = enabled(s)
        if domain.mode == "τ":
            label = AUTO
        else:
            value = play(s, alternate)
            label = draw(value) if domain.mode == "抽" else pick(domain.group, value)
        s = step(s, label).state
    return s
