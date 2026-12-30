"""独立期望值。仅使用正式协议数据，公开判定不接收控制域。"""
import json
from itertools import groupby

H = tuple("012")
S = ("J", *H)
VERSION = "931c8fd1c8f11c7343ee024d41d5c6e35feb13c9b4d17411b91776fe335bf5fe"


def wire(x):
    return json.dumps(x, ensure_ascii=False, sort_keys=True, separators=(",", ":")).encode()


def records(q, handle, log):
    views = {}
    for seat in (*S, "*"):
        first = q("observe", handle, seat="0" if seat == "*" else seat, length=0)["initial"]
        assert (first["secret"] is not None) == (seat == "J")
        messages, groups, actions = [], [], []
        for e in log:
            pick = e["label"].get("pick") if isinstance(e["label"], dict) else None
            if seat == "J" and pick and pick["group"] == ["J"]:
                actions.append([len(messages), pick["arg"]])
            part = [[m["kind"], m["args"]] for m in e["messages"]
                    if (set(m["audience"]) == set(S) if seat == "*" else seat in m["audience"])]
            count = sum(k == "选择" for k, _ in part)
            if count and seat != "*":
                groups.append([count])
            messages.extend(part)
        base = dict(initial=first, messages=messages)
        if seat != "*":
            assert q("observe", handle, seat=seat) == base
        if seat in H:
            g = q("observeGrouped", handle, audience=seat)
            assert g["views"] == [base] and g["choiceGroups"] == groups
        views[seat] = dict(base, groups=groups, actions=actions)
    for s in S:
        assert dict(views[s]["initial"], secret=None) == views["*"]["initial"]
    return views


def window(p):
    ms, initial = p["messages"], p["initial"]
    if not ms:
        return "首队长", H, None
    rows = [tuple(row) for k, args in ms if k == "盘面"
            for sep, row in groupby(args, lambda x: x == ";") if not sep]
    fields = {r[0]: r[-1] for r in rows if len(r) == 3 and r[1] == "="}
    phase = fields.get("阶段")
    if phase == "商议" and "轮" not in fields and initial["d"] == 1:
        return "轮初商议", H, None
    if phase == "2":
        return "剧作家放置", ("J",), "J"
    if phase == "3":
        start = rows[::-1].index(("阶段", "=", "3"))
        n = int(fields["队长"])
        for r in rows[len(rows)-start:]:
            if r[0] == "放置" and r[1] in H and r[-1] == "背":
                assert r[1] == str(n % 3)
                n += 1
        actor = str(n % 3)
        return "主人公放置", H if initial["talk"] else (actor,), actor
    if phase == "C推理" and initial["m"] == "LL":
        return "匿名独答", (), None
    if phase == "答题" and ms[-1][0] == "复原":
        roster, = [tuple(a) for k, a in ms if k == "资格"]
        assert roster and set(roster) <= set(H) and len(set(roster)) == len(roster)
        return "首题商议", roster, None


def expected(task, views, menu):
    if not task:
        return (), (), ()
    kind, slots, actor = task
    p = views["*"]
    receivers = slots
    if not slots:
        receivers = tuple(s for s in H if ["字母", ["C"]] in views[s]["messages"])
        assert len(receivers) == 1
    operators = (actor,) if actor else (() if slots else receivers)
    discussion = slots if not actor else (H if p["initial"]["talk"] else ())
    assert menu["mode"] == "选" and tuple(menu["group"]) == (operators or slots)
    assert tuple(menu["discussion"]) == discussion
    batch = tuple(wire(dict(views["J"] if s == "J" else p, scope=s, task=task,
                            settings=[VERSION, "投影1", "输入1", "无分布", 0, 0]))
                  for s in slots or ("匿名",))
    return receivers, operators, batch


def empty(session, ticket, seat):
    assert session.inputs(ticket, seat) is None
    assert session.deliver(ticket, seat) is None


def lifetime(cls, q, handle, seat):
    # 双实例取同一合法前缀，刻意消除所有值差异。
    fail = None

    def query(op, h, **kw):
        if op == fail:
            raise LookupError
        if op == "domain" and fail == "错组":
            return dict(q(op, h, **kw), group=[])
        return q(op, h, **kw)

    a, b = cls(query), cls(q)
    x, y = a.refresh(handle), b.refresh(handle)
    t, u = a.select(x, seat), b.select(y, seat)
    assert x == y and x is not y and t is not u
    value = b.inputs(u, seat)
    assert value and value == a.inputs(t, seat)
    empty(b, t, seat)
    empty(a, u, seat)
    assert a.select(y, seat) is None
    empty(a, t, seat)
    old = [t]
    for failmode in ("observe", "state", "domain", "错组", None):
        x = a.refresh(handle)
        t = a.select(x, seat)
        copy = a.review(handle)
        assert copy == x and copy is not x and a.inputs(t, seat) == value
        assert a.select(copy, seat) is None
        empty(a, t, seat)
        old.append(t)
        t = a.select(x, seat)
        new = a.select(x, seat)
        assert new is not t and a.inputs(new, seat) == value
        empty(a, t, seat)
        old.extend((new, t))
        fail = failmode
        if fail == "错组":
            wrong = a.refresh(handle)
            for s in S:
                assert a.select(wrong, s) is None and a.notice(wrong, s) is None
        elif fail:
            try:
                a.refresh(handle)
            except LookupError:
                pass
            else:
                raise AssertionError
        else:
            a.close()
        empty(a, new, seat)
        assert a.select(x, seat) is None
        for ticket in old:
            empty(a, ticket, seat)
        fail = None
        z = a.refresh(handle)
        fresh = a.select(z, seat)
        assert a.inputs(fresh, seat) == value
        for ticket in old:
            empty(a, ticket, seat)
        old.append(fresh)
    a.close()
    assert b.inputs(u, seat) == value
    b.close()
    empty(b, u, seat)

