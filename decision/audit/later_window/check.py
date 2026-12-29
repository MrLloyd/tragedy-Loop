"""仅离线验收。预测不接收句柄、控制域、路径名或步数。"""
from collections import Counter, defaultdict
from copy import deepcopy
from hashlib import file_digest
from pathlib import Path
import json
import runpy
import sys

AUDIT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(AUDIT.parents[1]), str(AUDIT)]
import replay
from preview.native import Engine, EXE
from decision.visibility.planning import PlanningSession

H = list("012")
S = ["J", *H]
stats = Counter()
modules = Counter()
matrix = Counter()
classes = defaultdict(set)
points = {}
position = "摘要"


def wire(x):
    return json.dumps(x, sort_keys=True, ensure_ascii=False, separators=(",", ":"))


def rows(args):
    row = []
    for item in args:
        if item == ";":
            assert row and "=" in row
            yield row
            row = []
        else:
            row.append(item)
    assert not row


def public(first, messages):
    assert first["secret"] is None
    phase, loop, leader, hand = "开局", 1, False, None
    for kind, args in messages:
        if kind != "盘面":
            continue
        batch = list(rows(args))
        for row in batch:
            match row:
                case ["阶段", "=", stage]:
                    phase = stage
                case ["队长", "=", _]:
                    leader = True
                case ["轮", "=", value]:
                    assert int(value) == loop + 1
                    loop += 1
        if ["阶段", "=", "轮初"] in batch and hand is None:
            assert loop == 1
            found = [r for r in batch if r[:2] == ["角色", "手下"]]
            assert not found or (len(found) == 1 and found[0][2:] in
                                 [["=", z, "活"] for z in ("医院","神社","都市","学校")])
            hand = bool(found)
    later = loop > 1
    assert not later or hand is not None
    vote = phase == "商议" and first["d"] == 1 and (not later or hand is False)
    return phase, loop, leader, hand, vote


def author(summary, initial, received):
    """在 S 上判断 J 是否正待选初区。"""
    phase, loop, leader, _, _ = summary
    if not any(c["name"] == "手下" for c in initial["secret"]["roster"]):
        return False
    if loop == 1:
        return leader and phase == "开局"
    for k, a in reversed(received):
        if k == "初区":
            return False
        if k == "盘面" and ["轮", "=", str(loop)] in rows(a):
            return phase == "商议"
    raise AssertionError


def cases():
    for name, c, moves, win in deepcopy(list(replay.fixtures())):
        if name not in ("乙", "癸对"):
            continue
        if name == "乙":
            for card, zone in [("临时工","都市"),("转校生","学校"),("神灵","神社")]:
                c["roster"].append(dict(name=card, origin=zone, sources=[],
                                        role=dict(front="平民",back=None)))
            c.setdefault("extra",{}).update(day=1,loop=2)
        c["roster"].append(dict(name="手下",origin=None,sources=[],role=dict(front="平民",back=None)))
        for i in (11 if name == "乙" else 9, 1):
            moves.insert(i,dict(pick=dict(group=["J"],arg=dict(area=dict(z="医院")))))
        yield "特殊"+name, c, moves, win
    yield from replay.fixtures()
    yield from runpy.run_path(str(AUDIT / "coverage/check.py"))["cases"]()
    for d in (0, 1):
        for talk in (0, 1):
            for hand in (False, True):
                c, moves = replay.fs([2, 1], d)
                c["talk"] = talk
                if hand:
                    c["roster"].append(dict(name="手下", origin=None, sources=[],
                                             role=dict(front="平民", back=None)))
                    for i in (10+d, 1):
                        moves.insert(i, dict(pick=dict(group=["J"], arg=dict(area=dict(z="医院")))))
                yield f"组合{d}{talk}{int(hand)}", c, moves, H


def run(engine, name, config, moves, win):
    global position
    position = name, "整段"
    def q(op, h, **kw):
        return engine.call(op, id=h, **kw)

    h = engine.call("initialize", config=config)["id"]
    full = q("expand", h, labels=moves)
    end = full["result"]["id"]
    assert q("outcome", end) == win
    first = {s:q("observe", h, seat=s)["initial"] for s in S}
    p = first["0"]
    assert all(dict(f, secret=None) == p for f in first.values())
    modules[p["m"]] += 1
    received = {s:[] for s in S}
    pub, joint, actions = [], [], []
    session = PlanningSession(q)
    saved = None
    for n, label in enumerate([*full["labels"], None]):
        position = name, n
        summary = public(p, pub)
        phase, loop, _, hand, vote = summary
        pending = author(summary, first["J"], received["J"])
        menu = q("domain", h)
        mode, group = menu["mode"], menu["group"]
        assert (mode == "自动") == (label == "auto")
        assert (mode == "终局") == (label is None)
        arg = menu["labels"][0]["pick"]["arg"] if mode == "选" and menu.get("labels") else {}
        actual_vote = "vote" in arg
        actual_area = "area" in arg
        if vote:
            assert actual_vote
        if phase == "商议":
            draw = mode == "抽" and loop == 1 and p["m"] == "LL"
            assert actual_vote or actual_area or draw or (mode == "自动" and p["d"] != 1)
            if loop > 1:
                matrix[p["d"], p["talk"], hand, mode, "".join(group)] += 1
                if p["d"] == 1:
                    classes[wire([p,pub])].add(tuple(group))
                    assert vote == (hand is False)
                    assert pending == actual_area
        if actual_vote:
            assert phase == "商议" and group == menu["discussion"] == H
            assert vote or (loop > 1 and hand)
        if actual_area:
            assert group == ["J"] and menu["discussion"] == (H if p["talk"] else [])
        stats[mode] += 1
        if mode != "自动":
            assert pending == actual_area
            stats["J初区"] += pending
            stats["首轮表决"] += vote and loop == 1
            stats["后轮可证"] += vote and loop > 1
            views = [dict(initial=first[s], messages=received[s]) for s in H]
            g = q("observeGrouped", end, audience="joint", authorized=True, length=n)
            assert g["views"] == views and g["choiceGroups"] == joint
            for s in S:
                view = dict(initial=first[s], messages=received[s])
                assert q("observe", h, seat=s) == q("observe", end, seat=s, length=n) == view
            stats["联合与回看"] += 1
            now = q("state", h)["now"]
            assert now["loop"] == loop
            assert (now["pc"] == "手下初区") == pending
            assert (now["pc"] == "商议") == actual_vote
            roles = dict(now["board"]["roles"])
            assert engine.project(now, list(roles))["characters"].keys() == roles.keys()
            if hand is not None:
                assert hand == any(c["name"] == "手下" for c in config["roster"])
            frame = session.refresh(h)
            reject = pending or (phase == "商议" and loop > 1) or mode in ("抽","终局") or (
                name.startswith("代行") and n in (40,44))
            old = None
            for s in S:
                ticket = session.select(frame, s)
                if old:
                    assert session.inputs(*old) is None and session.deliver(*old) is None
                if reject:
                    assert ticket is None and not frame.payloads and not session.notice(frame,s)
                    assert not session.permits(frame,s) and session.deliver(ticket,s) is None
                if vote and loop == 1:
                    assert bool(ticket) == (s in H) and not session.permits(frame,s)
                old = ticket, s
            if phase == "商议" and loop > 1 and not saved:
                saved = h, frame
            if label is None:
                assert not group and not menu["labels"] and q("outcome",h) == win
        if name in ("手下","乙","代行1","代行2") and n in (0,1,2,40,44,57,58):
            points[name,n] = (wire([p,pub]), wire([[first[s],received[s]] for s in H]+[joint]),
                              wire([first["J"],received["J"],actions]), group)
        if label is None:
            break
        if isinstance(label,dict) and label.get("pick",{}).get("group") == ["J"]:
            actions.append([len(received["J"]),label["pick"]["arg"]])
        step = q("step", h, label=label)
        h = step["id"]
        counts = [0,0,0]
        for m in step["entry"]["messages"]:
            audience = m["audience"]
            item = [m["kind"],m["args"]]
            if set(audience) == set(S):
                assert audience == S
                pub.append(item)
            for s in audience:
                received[s].append(item)
                if s in H and item[0] == "选择":
                    counts[int(s)] += 1
        if any(counts):
            joint.append(counts)
    if saved:
        handle, prior = saved
        review = session.review(handle)
        assert review == prior and review is not prior
        assert all(session.select(review,s) is None for s in S)
        stats["后轮旧帧"] += 1
    session.close()


def main():
    global position
    for exe, digest in [(EXE, replay.digest), (EXE.with_name("status.exe"),
            "cd1001dfcf822dfe876325c07f08fc269bc36200f7c28eea8c38a167313ad6c9")]:
        with exe.open("rb") as f:
            assert file_digest(f,"sha256").hexdigest() == digest
        print(exe.name,digest)
    engine = Engine()
    try:
        for case in cases():
            run(engine,*deepcopy(case))
    finally:
        engine.close()
    position = "成对"
    assert points["手下",0][0] == points["乙",0][0]
    for a,b in [(("手下",1),("手下",2)),(("手下",57),("手下",58)),
                (("代行1",40),("代行1",44)),(("代行1",44),("代行2",44))]:
        x,y = points[a],points[b]
        assert x[:2] == y[:2] and x[3] != y[3]
        if a[0] == "手下":
            assert (x[2] == y[2]) == (a[1] == 1)
    assert len(modules) == 9 and stats["后轮可证"] and stats["J初区"]
    assert all(v in ({tuple(H)}, {tuple(H),("J",)}) for v in classes.values())
    print("通过。初见同值、手下 1/2、57/58、代行 40/44 和换派 44 均符合预期。")
    print("路径",sum(modules.values()),dict(modules))
    print("切点",dict(stats))
    print("后轮 d=1 公开类",len(classes),"其中控制分歧",sum(len(v)>1 for v in classes.values()))
    print("后轮商议  d talk 首轮手下行 模式 组 次数")
    for key,count in sorted(matrix.items(),key=lambda x:str(x[0])):
        print(*key,count)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("请开启断言")
    try:
        main()
    except Exception as exc:
        tb = exc.__traceback__
        while tb:
            print(Path(tb.tb_frame.f_code.co_filename).name,tb.tb_lineno)
            tb = tb.tb_next
        raise SystemExit(f"失败 {position} {type(exc).__name__}") from None

