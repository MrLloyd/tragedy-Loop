"""仅供串行、已认证的离线主持端。公开操作不接收句柄或快照。"""
from dataclasses import dataclass
from functools import wraps
import hashlib
import json

from preview.native import Engine
from . import _Cache, _encode, SEATS
from .later import _panel
from .values import H, Input, Task
from .planning import PlanningSession


def _require(ok):
    if not ok:
        raise ValueError("离线帧核对失败")


def _opening(config, state, public):
    """只核对 CastingWire、projectConfig 和 first 的线格式。"""
    extra = {k: config["extra"].get(k) for k in
             ("b", "t", "added", "copy", "territory", "limit", "loop", "day", "y2")}
    projected = dict(config, extra=extra, d=config.get("d"))
    _require(_encode(state["config"]) == _encode(projected))
    now = state["now"]
    fixed = {k: projected[k] for k in ("m", "talk", "loops", "days", "d")}
    calendar = config["calendar"]
    expected = dict(fixed, dProvided="d" in config, pc="首队长", phase="开局",
                    calendar=[[r["day"], [r["title"], [r["note"], [r["event"],
                               [r["actor"], r["secret"]]]]]] for r in calendar])
    expected.update({k: config[k] for k in ("seats", "special", "title", "y", "x")})
    expected.update({"extra." + k: v for k, v in extra.items()})
    expected["roster"] = []
    for card in config["roster"]:
        role = card["role"]
        face = None if role is None else [role["front"], role["back"]]
        expected["roster"].append([card["name"], [face, [card["origin"], card["sources"]]]])
    _require(_encode({k: now[k] for k in expected}) == _encode(expected))
    fixed.update(secret=None, calendar=[[r["day"], [r["title"], r["note"]]] for r in calendar])
    for k in ("rules", "roles", "incidents"):
        _require(type(public[k]) is list and all(type(x) is str for x in public[k]))
        fixed[k] = public[k]
    _require(_encode(public) == _encode(fixed))
    return projected


def _guard(method):
    @wraps(method)
    def run(self, *args, **kwargs):
        try:
            _require(self._frames and self._engine.proc is self._process)
            return method(self, *args, **kwargs)
        except BaseException:
            self.close()
            raise
    return run


@dataclass(frozen=True, slots=True)
class _Frame:
    handle: int
    entries: tuple[bytes, ...]
    menu: bytes


_AREA = Task("手下初区", ("J",), "J")
_ZONES = ("医院", "神社", "都市", "学校")
# 固定版 F4 的三份公开目录只按模组取值。防止多次查询共同漏项。
_CATALOGS = {
    "FS": "f9caf94a040fa3aab5f5be46a47ad2e59650aa6896122eaf243c666d41a377b6",
    "BTX": "008f6bacdd85862311ff3b5ccd9f7386c43d9423f3deb4ce6d3f919ea3b21221",
    "BTX+": "7af961aeea489b28d53760033e8de4bbcb2ab0fbf41528816e21d494b324591d",
    "MZ": "88a82295fda33944a03b0db6303bad59f6b415b7b53a924a6c9445cc4fe8f717",
    "MC": "93627dcb2c78829f812dd91529549262e245eba14c2a40ce233b5a10d9005f49",
    "HSA": "7a6f27ba48fa5c78050d93d70f4a8e3c6795019ce749b25e4e33d17dd6b33220",
    "WM": "bb734d8b65ae5a0c033a1ad45a98f9e81abbe83614fdd72798d186a3585ceac5",
    "AHR": "1a21c7bdfdda52c9992ff1e07401f9c4fe42a423d73eb973c38aaca255de1cb7",
    "LL": "98955f307999dc23d193df51f4f9b45b9ccc49e03ed4192d3a995771185d2ca7",
}


def _area_window(view):
    """只读已核 J 初见与交错实收。"""
    config = json.loads(view.initial)["secret"]
    cards = [card for card in config["roster"] if card["name"] == "手下"]
    if not cards:
        return None
    _require(len(cards) == 1 and cards[0]["origin"] is None)
    loop, phase, leader, reports = 1, "开局", None, 0
    for kind, args in view.messages:
        if kind == "初区":
            _require(len(args) == 1 and args[0] in _ZONES)
            reports += 1
        elif kind == "盘面":
            cells = _panel(args)
            if ("队长",) in cells:
                leader, = cells["队长",]
                _require(leader in H)
            if ("阶段",) in cells:
                phase, = cells["阶段",]
            if ("轮",) in cells:
                loop += 1
                _require(cells["轮",] == (str(loop),) and loop <= config["loops"])
    if leader and reports == loop - 1 and phase == ("开局" if loop == 1 else "商议"):
        return loop, phase, leader
    return None


def _verify_area(frame, window, initial):
    """仅否决。对照整份域，禁止从真实控制生成任务。"""
    now = json.loads(frame.entries[-1])["after"]
    _require(now["pc"] == "手下初区" and
             _encode((now["loop"], now["phase"], now["leader"])) == _encode(window))
    catalogs = _encode([initial[k] for k in ("rules", "roles", "incidents")])
    _require(hashlib.sha256(catalogs).hexdigest() == _CATALOGS[initial["m"]])
    expected = dict(mode="选", group=["J"], discussion=H if initial["talk"] else [],
                    labels=[{"pick": {"group": ["J"], "arg": {"area": {"z": z}}}}
                            for z in _ZONES])
    _require(frame.menu == _encode(expected))


def _check_area_edge(pc, edge):
    """只在显式私票实验中，接纳停点前核对回执。"""
    messages = edge["messages"]
    if pc == "首队长":
        first = edge["label"]["pick"]["arg"]["leader"]["i"]
        _require(str(first) in H and messages == [
            dict(kind="盘面", args=["队长", "=", str(first), ";"], audience=list(SEATS))])
    if pc == "轮前" and edge["after"]["pc"] == "手下初区":
        _require(edge["label"] == "auto" and messages == [])
    reports = [m for m in messages if m["kind"] == "初区"]
    if pc == "手下初区":
        pick = edge["label"]["pick"]
        z = pick["arg"]["area"]["z"]
        _require(pick["group"] == ["J"] and z in _ZONES and
                 reports == [dict(kind="初区", args=[z], audience=["J"])] and
                 not any(m["kind"] == "选择" for m in messages))
    else:
        _require(not reports)


class VerifiedHost:
    """独占一局。用 contextlib.closing 管理生命周期。"""

    def __init__(self, config, *, offline_j_private=False):
        _require(type(offline_j_private) is bool)
        self._private_cache = _Cache() if offline_j_private else None
        self._grant = None
        self._frames = []
        self._engine = Engine()
        self._session = None
        try:
            self._process = self._engine.proc
            self._session = PlanningSession.offline(self._engine)
            self._session._verified = True
            config = json.loads(_encode(config))
            start = self._engine.call("initialize", config=json.loads(_encode(config)))
            _require(start["entry"] is None)
            h = start["id"]
            state = self._engine.call("state", id=h)
            _require(state["log"] == [])
            grouped = self._engine.call("observeGrouped", id=h, audience="0")
            public = grouped["views"][0]["initial"]
            projected = _opening(config, state, public)
            _require(_encode(grouped) == _encode(dict(
                views=[dict(initial=public, messages=[])], choiceGroups=[])))
            initial = {}
            for seat in SEATS:
                view = self._engine.call("observe", id=h, seat=seat)
                expected = dict(public, secret=projected) if seat == "J" else public
                _require(_encode(view) == _encode(dict(initial=expected, messages=[])))
                initial[seat] = _encode(expected)
            self._config = _encode(projected)
            self._initial_now = _encode(state["now"])
            self._initial = initial
            self._session._query = self._query
            self._install(h, ())
        except BaseException:
            self.close()
            raise

    def close(self):
        self._grant = None
        if self._session is not None:
            self._session.close()
        self._frames.clear()
        self._engine.close()

    def _install(self, handle, entries):
        _require(type(handle) is int)
        menu = self._engine.call("domain", id=handle)
        _require(menu["mode"] in ("选", "抽", "终局"))
        self._frames.append(_Frame(handle, entries, _encode(menu)))
        self._session.refresh(handle)

    def _query(self, op, frame, **kw):
        # 仅内部回看可选择栈内祖先。普通刷新使用当前数值句柄。
        if type(frame) is int:
            _require(frame == self._frames[-1].handle)
            frame = self._frames[-1]
        else:
            _require(any(frame is f for f in self._frames))
        value = self._engine.call(op, id=frame.handle, **kw)
        if op == "state":
            log = value["log"]
            _require(type(log) is list and len(log) == len(frame.entries))
            for edge, saved in zip(log, frame.entries):
                _require(_encode(edge) == saved)
            expected = _encode(log[-1]["after"]) if log else self._initial_now
            _require(_encode(value["now"]) == expected and _encode(value["config"]) == self._config)
            return {"log": log}
        if op == "observe":
            _require(_encode(value["initial"]) == self._initial[kw["seat"]])
        else:
            _require(op == "domain" and _encode(value) == frame.menu)
        return value

    @_guard
    def advance(self, label):
        self._grant = None
        self._session.close()
        current = self._frames[-1]
        move = json.loads(_encode(label))
        _require(type(move) is dict)
        run = self._engine.call("expand", id=current.handle, labels=[move])
        labels = run["labels"]
        _require(type(labels) is list and labels and _encode(labels[0]) == _encode(move)
                 and all(x == "auto" for x in labels[1:]))
        h = current.handle
        added = []
        if self._private_cache is not None:
            pc = json.loads(current.entries[-1])["after"]["pc"] if current.entries else "首队长"
        for item in labels:
            step = self._engine.call("step", id=h, label=item)
            h = step["id"]
            entry = step["entry"]
            _require(_encode(entry["label"]) == _encode(item))
            if self._private_cache is not None:
                _check_area_edge(pc, entry)
                pc = entry["after"]["pc"]
            added.append(_encode(entry))
        result = run["result"]
        _require(_encode(result["entry"]) == added[-1])
        self._install(result["id"], current.entries + tuple(added))

    @_guard
    def undo(self):
        self._grant = None
        self._session.close()
        _require(len(self._frames) > 1)
        self._frames.pop()
        self._session.refresh(self._frames[-1].handle)

    @_guard
    def review(self):
        """只核对上一个停点，不返回历史或票据。"""
        _require(len(self._frames) > 1)
        self._session.review(self._frames[-2])

    @_guard
    def select(self, seat):
        self._grant = None
        snapshot = self._session.refresh(self._frames[-1].handle)
        if self._private_cache is not None and type(seat) is str and seat == "J":
            view = snapshot.record.author
            window = _area_window(view)
            if window:
                _verify_area(self._frames[-1], window, json.loads(view.initial))
                batch = self._private_cache.batch((Input("J", view, _AREA),))
                ticket = object()
                self._grant = (ticket, snapshot, self._session._selection, batch)
                return ticket
        return self._session.select(snapshot, seat)

    def _private_inputs(self, ticket, seat):
        if self._grant and type(seat) is str and seat == "J":
            issued, snapshot, selection, batch = self._grant
            if (ticket is issued and snapshot is self._session._current
                    and selection is self._session._selection):
                return batch
        return None

    def _check_current(self):
        _require(self._session.review(self._frames[-1]) == self._session._current)

    @_guard
    def inputs(self, ticket, seat):
        self._check_current()
        if batch := self._private_inputs(ticket, seat):
            return batch
        return self._session.inputs(ticket, seat)

    @_guard
    def deliver(self, ticket, seat):
        self._check_current()
        if self._private_inputs(ticket, seat):
            return _AREA.kind, _AREA.slots
        return self._session.deliver(ticket, seat)
