"""仅供串行、已认证的离线主持端。公开操作不接收句柄或快照。"""
from dataclasses import dataclass
from functools import wraps
import json

from preview.native import Engine
from . import _encode, SEATS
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


class VerifiedHost:
    """独占一局。用 contextlib.closing 管理生命周期。"""

    def __init__(self, config):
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
        for item in labels:
            step = self._engine.call("step", id=h, label=item)
            h = step["id"]
            entry = step["entry"]
            _require(_encode(entry["label"]) == _encode(item))
            added.append(_encode(entry))
        result = run["result"]
        _require(_encode(result["entry"]) == added[-1])
        self._install(result["id"], current.entries + tuple(added))

    @_guard
    def undo(self):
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
        snapshot = self._session.refresh(self._frames[-1].handle)
        return self._session.select(snapshot, seat)

    def _check_current(self):
        _require(self._session.review(self._frames[-1]) == self._session._current)

    @_guard
    def inputs(self, ticket, seat):
        self._check_current()
        return self._session.inputs(ticket, seat)

    @_guard
    def deliver(self, ticket, seat):
        self._check_current()
        return self._session.deliver(ticket, seat)
