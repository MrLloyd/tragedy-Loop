"""离线可信端。query 是受信正式进程的同步请求接口。"""
from dataclasses import dataclass
import json

from .later import guaranteed
from .values import H, SEATS, Input, Task, View, public_task


def _encode(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode()


@dataclass(frozen=True, slots=True)
class _Record:
    public: View
    author: View
    letters: tuple

    def view(self, seat):
        if seat not in SEATS:
            raise ValueError("未知席位")
        return self.author if seat == "J" else self.public


def _array(value):
    if type(value) is not list:
        raise ValueError("应为数组")
    return value


def _seats(value):
    seats = _array(value)
    if (any(type(s) is not str or s not in SEATS for s in seats)
            or len(set(seats)) != len(seats)):
        raise ValueError("席位无效或重复")
    return tuple(seats)


def _message(msg):
    if (type(msg) is not dict or msg.keys() != {"kind", "args", "audience"}
            or type(msg["kind"]) is not str or not msg["kind"]
            or any(type(a) is not str for a in _array(msg["args"]))):
        raise ValueError("发布格式错误")
    audience = _seats(msg["audience"])
    # 分量回执保留自己的受众序。只有全席发布有固定线序。
    if not audience or (len(audience) == len(SEATS) and audience != SEATS):
        raise ValueError("发布受众错误")
    return audience, (msg["kind"], tuple(msg["args"]))


def _project(query, handle, *, verify=False, verified=False):
    # 只从同一正式句柄取值。丢掉状态、原步号、候选域及静默步。
    first = query("observe", handle, seat="0")
    initial = first["initial"]
    author = query("observe", handle, seat="J")
    if (set(initial) != {"m", "talk", "secret", "rules", "roles", "incidents",
                         "loops", "days", "d", "calendar"} or initial["secret"] is not None
            or dict(author["initial"], secret=None) != initial):
        raise ValueError("初见格式不符")
    public, own, groups, actions = [], [], [], []
    letters = {s: [] for s in H}
    received = {s: [] for s in SEATS}
    for edge in _array(query("state", handle)["log"]):
        label = edge["label"]
        pick = label.get("pick") if isinstance(label, dict) else None
        if pick and pick["group"] == ["J"]:
            # 本人已提交参数，以此前可见消息数定位，删除路由封套。
            actions.append((len(own), _encode(pick["arg"])))
        count = 0
        for msg in _array(edge["messages"]):
            audience, item = _message(msg)
            if verified and item[0] == "初区" and audience != ("J",):
                raise ValueError("初区受众错误")
            if verify:
                if item[0] == "盘面" and audience != SEATS:
                    raise ValueError("盘面受众不完整")
                for seat in audience:
                    received[seat].append(item)
            if item[0] == "字母":
                if (len(audience) != 1 or audience[0] not in H
                        or item[1] not in (("A",), ("B",), ("C",))):
                    raise ValueError("字母受众错误")
                letters[audience[0]].append(item[1])
            if audience == SEATS:
                public.append(item)
            if "J" in audience:
                own.append(item)
                count += item[0] == "选择"
        if count:
            groups.append((count,))
    if [[k, list(a)] for k, a in own] != author["messages"]:
        raise ValueError("本人回查不符")
    if verify:
        if type(author["initial"].get("secret")) is not dict:
            raise ValueError("缺少本人初见")
        views = {"J": author, "0": first}
        for seat in SEATS:
            view = views[seat] if seat in views else query("observe", handle, seat=seat)
            expected = author["initial"] if seat == "J" else initial
            if (_encode(dict(expected, secret=None)) != _encode(initial)
                    or _encode(view) != _encode(dict(initial=expected, messages=received[seat]))):
                raise ValueError("同句柄受众列不符")
    return _Record(View(_encode(initial), tuple(public)),
                   View(_encode(author["initial"]), tuple(own), tuple(groups), tuple(actions)),
                   tuple(tuple(letters[s]) for s in H))


class _Cache:
    """每会话独占，摘要只定位桶，完整值决定复用。"""
    def __init__(self):
        self.buckets = {}

    def prepare(self, value):
        bucket = self.buckets.setdefault((value.scope, hash(value)), [])
        for saved, payload in bucket:
            if saved == value:
                return payload
        payload = value.encode()
        bucket.append((value, payload))
        return payload

    def batch(self, inputs):
        # 只复制本批可能改动的桶。整批成功后一次替换。
        staged = _Cache()
        staged.buckets = self.buckets.copy()
        for value in inputs:
            key = value.scope, hash(value)
            if key in self.buckets:
                staged.buckets[key] = self.buckets[key].copy()
        payloads = tuple(staged.prepare(value) for value in inputs)
        self.buckets = staged.buckets
        return payloads


def _notify(task, seat, letters):
    """只给当前席读自己的通知依据。"""
    if task.kind == "匿名独答":
        return seat in H and letters == (("C",),)
    return seat in task.slots


def _check(task, record, menu):
    """仅在可信端核对，不把真组用作选槽或缓存条件。"""
    if menu["mode"] != "选":
        return False
    if task.kind == "匿名独答":
        if sorted(record.letters) != [(("A",),), (("B",),), (("C",),)]:
            return False
        expected = (H[record.letters.index((("C",),))],)
        discussion = ()
    else:
        expected = (task.actor,) if task.actor else task.slots
        if task.actor:
            discussion = H if json.loads(record.public.initial)["talk"] else ()
        else:
            discussion = task.slots
    return _seats(menu["group"]) == expected and _seats(menu["discussion"]) == discussion


@dataclass(frozen=True, slots=True)
class Audit:
    """仅供可信端测试。任何字段均不可整体下发。"""
    record: _Record
    inputs: tuple
    status: str
    window: tuple
    payloads: tuple

    def notice(self, seat):
        """仅供内部复算原时点。投递必须走 Session.notice。"""
        if type(seat) is not str or seat not in SEATS or not self.inputs or self.status != "已核窗口":
            return None
        task = self.inputs[0].task
        own = self.record.letters[H.index(seat)] if seat in H else ()
        return task.kind if _notify(task, seat, own) else None


class Session:
    """一局一个实例。仅可信端可指定当前句柄，回看用 review。"""
    def __init__(self, query):
        self._engine = None
        self._verified = False
        self._query = query
        self._cache = _Cache()
        self._current = None

    def _read(self, handle, *, review=False):
        strict = self._engine is not None
        record = _project(self._query, handle, verify=strict, verified=self._verified)
        task = public_task(record.public)
        if strict and guaranteed(record.public) and task and task.kind == "后轮待核":
            task = Task("轮初商议", H)
        inputs = ()
        if task and task.kind != "后轮待核":
            scopes = task.slots or ("匿名",)
            inputs = tuple(Input(scope, record.public if scope == "匿名" else record.view(scope), task)
                           for scope in scopes)
        if not self._verified:
            payloads = tuple(self._cache.prepare(x) for x in inputs)
        menu = self._query("domain", handle)
        status, window = "等待", ()
        if menu["mode"] == "选":
            status = "未证"
            if task and (inputs or not strict) and _check(task, record, menu):
                window = tuple(menu["discussion"])
                status = "已核窗口"
        # 后轮同一公开阶段可夹有 J 私选初区。只供内部核对，不凭真组发通知。
        if task and task.kind == "后轮待核":
            status = "未证"
        if strict and task and task.kind == "轮初商议":
            votes = [{"pick": {"group": H, "arg": {"vote": {"giveUp": x}}}}
                     for x in (False, True)]
            if status != "已核窗口" or _encode(menu["labels"]) != _encode(votes):
                raise ValueError("表决域不符")
        if self._verified:
            payloads = (self._cache.batch(inputs) if not review and status == "已核窗口"
                        else tuple(x.encode() for x in inputs))
        return Audit(record, inputs, status, window, payloads)

    def refresh(self, handle):
        self._current = None
        self._current = self._read(handle)
        return self._current

    def review(self, handle):
        return self._read(handle, review=True)

    def notice(self, snapshot, seat):
        """可信端按已认证席位取当前提示，快照本身不得转交。"""
        if snapshot is None or snapshot is not self._current:
            return None
        return snapshot.notice(seat)

    def permits(self, snapshot, seat):
        """复核当前个人操作位，不接受共同代表，不提交任何标签。"""
        if not self.notice(snapshot, seat):
            return False
        task = snapshot.inputs[0].task
        return task.actor == seat or task.kind == "匿名独答"
