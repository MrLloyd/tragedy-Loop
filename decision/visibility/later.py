"""同版完整公开列上的后轮判据。无来源认证能力。"""
import json

_BOARDS = {"学校", "都市", "神社", "医院"}
_WIDTH = {**dict.fromkeys(("轮", "日", "阶段", "队长", "领地", "槽", "世界"), 1),
          **dict.fromkeys(("角色", "附着", "封锁", "标志"), 2),
          **dict.fromkeys(("实物", "放置", "已用", "除外"), 3)}


def _require(condition):
    if not condition:
        raise ValueError("公开盘差证据异常")


def _panel(args):
    cells = {}
    start = 0
    while start < len(args):
        end = args.index(";", start)
        row = args[start:end]
        _require(row.count("=") == 1 and all(row))
        split = row.index("=")
        key, value = row[:split], row[split+1:]
        _require(key and len(key) == _WIDTH.get(key[0]) and key not in cells and value)
        if key[0] == "角色":
            _require(value == ("撤下",) or
                     (len(value) == 2 and value[0] in _BOARDS | {"远方"}
                      and value[1] in ("活", "死")))
        elif key[0] != "标志":
            _require(len(value) == 1)
        cells[key] = value
        start = end + 1
    _require(cells)
    return cells


def guaranteed(public):
    """只从首轮复原到轮初的整报取证，后续差分不改变首证。"""
    first = json.loads(public.initial)
    module, switch = first["m"], first["d"]
    _require(first["secret"] is None and type(first["talk"]) is int
             and first["talk"] in (0, 1))
    if module == "LL":
        _require(switch is None and first["talk"] == 0)
        return False
    _require(module in ("FS", "BTX", "BTX+", "MZ", "MC", "HSA", "WM", "AHR")
             and type(switch) is int and switch in (0, 1))
    phase, loop, hand = "开局", 1, None
    for kind, args in public.messages:
        if kind != "盘面":
            continue
        cells = _panel(args)
        stage = cells.get(("阶段",), (phase,))[0]
        if hand is None and stage in ("开局", "商议", "复原"):
            _require(all(key[0] != "角色" for key in cells))
        if ("阶段",) in cells:
            _require(stage != phase and stage != "撤下")
        if ("轮",) in cells:
            _require(hand is not None and cells["轮",] == (str(loop+1),)
                     and stage == "商议")
            loop += 1
        elif stage == "商议" and phase != stage:
            _require(loop == 1 and phase == "开局")
        if loop == 1 and phase != stage:
            if stage == "复原":
                _require(phase == "商议" and hand is None)
            if stage == "轮初" or phase == "复原":
                _require(phase == "复原" and stage == "轮初" and hand is None)
                for key, value in cells.items():
                    if key[0] == "角色":
                        _require(len(value) == 2 and value[1] == "活")
                hand = ("角色", "手下") in cells
                if hand:
                    _require(cells["角色", "手下"][0] in _BOARDS)
        phase = stage
    return loop > 1 and phase == "商议" and switch == 1 and hand is False
