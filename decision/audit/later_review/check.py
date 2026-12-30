"""第三组离线复核。仅用旧夹具的制作和外部标签，不导入被审判据。"""
import hashlib
import runpy
import sys
from collections import Counter
from copy import deepcopy
from pathlib import Path

AUDIT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(AUDIT.parents[1]), str(AUDIT)]
import replay
from preview.native import Engine, EXE
from decision.visibility.planning import PlanningSession

H = list("012")
ALL = ["J", *H]
Z = ("学校", "都市", "医院", "神社")
stats = Counter()
pairs = {}


def require(ok):
    if not ok:
        raise ValueError("盘差证据不足")


def read_panel(tokens):
    # 仅折叠相关字段。其他行的来源由正式整步保证。
    out = {}
    i = 0
    while i < len(tokens):
        end = tokens.index(";", i)
        line = tokens[i:end]
        require(line.count("=") == 1)
        n = line.index("=")
        key, val = tuple(line[:n]), line[n+1:]
        require(key and val and key not in out)
        if key[0] in ("轮", "阶段", "队长"):
            require(len(key) == len(val) == 1 and val != ["撤下"])
        if key[0] == "角色":
            require(len(key) == 2 and (val == ["撤下"] or
                    (len(val) == 2 and val[1] in ("活", "死"))))
        out[key] = val
        i = end + 1
    require(out)
    return out


def evidence(first, public):
    require(first["secret"] is None)
    phase, loop, leader, hand = "开局", 1, None, None
    board = {}
    for kind, args in public:
        if kind != "盘面":
            continue
        cells = read_panel(args)
        old = phase
        phase = cells.get(("阶段",), [phase])[0]
        leader = cells.get(("队长",), [leader])[0]
        if ("轮",) in cells:
            require(cells["轮",] == [str(loop+1)] and hand is not None)
            loop += 1
        for key, val in cells.items():
            if key[0] == "角色":
                if val == ["撤下"]:
                    require(key[1] in board)
                    del board[key[1]]
                else:
                    board[key[1]] = val
        if phase == "轮初" and old != phase and loop == 1:
            require(old == "复原" and hand is None)
            hand = ("角色", "手下") in cells
            if hand:
                require(cells["角色", "手下"] in [[z, "活"] for z in Z])
    vote = loop > 1 and first["d"] == 1 and phase == "商议" and hand is False
    return loop, phase, leader, hand, board, vote


def j_pending(summary, own, received):
    loop, phase, leader = summary[:3]
    if not any(x["name"] == "手下" for x in own["secret"]["roster"]):
        return False
    # 每次跨轮必经前一轮的唯一私报，按总数另算，不搜索最近一条轮号。
    count = sum(k == "初区" for k, _ in received)
    return count == loop-1 and (phase == "商议" if loop > 1 else
                                phase == "开局" and leader is not None)


def card(name, origin):
    return dict(name=name, origin=origin, sources=[], role=dict(front="平民", back=None))


def area(z):
    return dict(pick=dict(group=["J"], arg=dict(area=dict(z=z))))


def samples():
    vote = replay.fs([2])[1][1]
    for i in (2, 4, 6, 8, 10, 12, 14):
        for hand in (False, True):
            a = deepcopy(replay.cases[i])
            c, m = a["config"], a["inputs"]
            c.update(d=1, loops=4, talk=int(hand) ^ (i//2 % 2))
            c["title"] = "盘面;角色 手下 = 医院 活;"
            c["calendar"][0]["note"] = ";"
            if i == 6:
                c["calendar"][0]["title"] = "手下;阶段 = 商议;"
            if hand:
                c["roster"].append(card("手下", None))
            if i == 2:
                c["roster"].extend([card("临时工","都市"), card("神灵","神社"),
                                    card("转校生","学校"), dict(card("模仿犯","都市"), role=None)])
                c["extra"].update(copy="手下" if hand else "职员", day=1, loop=3)
            turns = [m[1:8]]*3
            if i == 10:
                turns = [m[1:]]
            if i == 12:
                turns = [m[1:10]]
            if i == 14:
                turns = [m[1:9], m[9:17]]
            moves = m[:1]
            for z, turn in zip(["神社","神社","学校","都市"], turns+[[]]):
                if hand:
                    moves.append(area(z))
                if turn:
                    moves.extend([vote, *turn])
            yield c["m"]+str(int(hand)), c, moves
    for name, c, m, _ in replay.fixtures():
        if name in ("乙", "乙换角", "己", "癸转", "WM对照"):
            yield name, c, m
        if name == "癸转":
            c, m = deepcopy((c, m))
            c["roster"].append(card("手下", None))
            for i in (9, 1):
                m.insert(i, area("医院"))
            yield "LL手下", c, m
    for name, c, m, _ in runpy.run_path(str(AUDIT/"coverage/check.py"))["cases"]():
        if name in ("手下","代行1","代行2"):
            yield name, c, m
    for talk in (0, 1):
        c, m = replay.fs([2, 1], 0)
        c["talk"] = talk
        c["roster"].append(card("手下", None))
        for i in (10, 1):
            m.insert(i, area("医院"))
        yield "关闭"+str(talk), c, m


def check(e, name, c, moves):
    def q(op, handle, **kwargs):
        return e.call(op, id=handle, **kwargs)

    h = start = e.call("initialize", config=c)["id"]
    full = q("expand", h, labels=moves)
    end = full["result"]["id"]
    assert [x for x in full["labels"] if x != "auto"] == moves
    first = {s:q("observe", h, seat=s)["initial"] for s in ALL}
    p = first["0"]
    assert all(dict(x, secret=None) == p for x in first.values())
    pub, groups, received = [], [], {s:[] for s in ALL}
    session = PlanningSession(q)
    root = session.refresh(start)
    ticket = session.select(root,"0")
    assert session.inputs(ticket,"0")
    session.select(root,"1")
    assert session.inputs(ticket,"0") is None
    ticket = session.select(root,"0")
    previous = None
    windows = Counter()
    for n, label in enumerate(full["labels"]+[None]):
        summary = evidence(p, pub)
        loop, phase, leader, hand, board, vote = summary
        pending = j_pending(summary, first["J"], received["J"])
        menu = q("domain", h)
        mode = menu["mode"]
        stop = mode != "自动"
        assert stop == (label != "auto") and (label is None or mode != "终局")
        stats["I"] += 1
        stats["S"] += stop
        stats["房间候选"] += stop and mode != "抽"
        args = menu["labels"][0]["pick"]["arg"] if mode == "选" and menu.get("labels") else {}
        if stop or loop > 1:
            assert pending == ("area" in args)
        if pending and stop:
            assert menu["group"] == ["J"] and menu["discussion"] == (H if p["talk"] else [])
        later = loop > 1 and phase == "商议"
        if later:
            if p["d"] == 1:
                assert stop and (("vote" in args) != pending)
                if "vote" in args:
                    assert menu["group"] == menu["discussion"] == H
                assert vote == (not hand)
            else:
                assert not vote and stop == pending
            windows["私选" if pending else "可证" if vote else "不辨" if stop else "自动"] += 1
        if stop or phase in ("复原","轮初","商议") or pending:
            now = q("state", h)["now"]
            assert (loop,phase,leader) == (now["loop"],now["phase"],now["leader"])
            loc = now["settledLoc"] or now["loc"]
            assert board == {a:[z,"死" if a in now["dead"] else "活"] for a,z in loc}
            if hand is not None:
                assert hand == any(a["name"] == "手下" for a in c["roster"])
            if stop or loop > 1:
                assert pending == (now["pc"] == "手下初区")
            if later:
                assert now["pc"] == ("手下初区" if pending else "商议")
            if stop:
                keys = list(dict(now["board"]["roles"]))
                assert set(e.project(now,keys)["characters"]) == set(keys)
            if name.startswith("BTX") and "+" not in name and phase == "轮初":
                assert ("神灵" in board) == (loop >= 3)
                assert "模仿犯" in board and "临时工" in board
                assert "临时工？" not in board and "转校生" not in board
                if hand:
                    assert board["手下"][0] == now["henchman"]
        if stop or pending or later:
            views = {s:dict(initial=first[s],messages=received[s]) for s in ALL}
            for s in ALL:
                assert q("observe",h,seat=s) == views[s] == q("observe",end,seat=s,length=n)
            joint = q("observeGrouped",h,audience="joint",authorized=True)
            assert joint["views"] == [views[s] for s in H] and joint["choiceGroups"] == groups
            if later and p["d"] == 1 and hand:
                if pending:
                    previous = deepcopy((pub,joint,received["J"]))
                else:
                    assert previous and previous[:2] == (pub,joint) and previous[2] != received["J"]
                    stats["同观相邻对"] += 1
                    previous = None
            if name in ("手下","代行1","代行2") and n in (1,2,40,44,57,58):
                pairs[name,n] = deepcopy((p,pub,joint,menu["group"],views["J"]))
            if name in ("乙","乙换角") and later:
                pairs[name,loop] = deepcopy((p,pub,summary,first["J"]))
            if stop and (later or pending or mode in ("抽","终局") or
                         (name.startswith("代行") and n in (40,44))):
                frame = session.refresh(h)
                assert not frame.payloads
                for s in ALL:
                    assert session.select(frame,s) is None and not session.notice(frame,s)
                    assert session.deliver(None,s) is None
        if label is None:
            assert q("outcome",h) == q("outcome",end)
            break
        step = q("step", h, label=label)
        h = step["id"]
        counts = [0]*3
        for msg in step["entry"]["messages"]:
            audience = msg["audience"]
            assert len(set(audience)) == len(audience)
            item = [msg["kind"],msg["args"]]
            if set(audience) == set(ALL):
                pub.append(item)
            for s in audience:
                received[s].append(item)
                if s in H and item[0] == "选择":
                    counts[int(s)] += 1
        if any(counts):
            groups.append(counts)
    assert previous is None
    restored = session.refresh(start)
    assert restored == root and session.inputs(ticket,"0") is None
    assert session.select(root,"0") is None
    assert session.inputs(session.select(restored,"0"),"0")
    session.close()
    if name == "己":
        assert hand is None
    print(name, loop, *[windows[x] for x in ("可证","私选","不辨","自动")], flush=True)

def faults(e):
    for change in ("同名","多字段","假名","普通标题"):
        c, _ = replay.fs([2])
        if change == "同名":
            c["roster"].append(card("医生","医院"))
        elif change == "多字段":
            c["calendar"][0]["other"] = "手下"
        elif change == "假名":
            c["roster"].append(card("手下;","医院"))
        else:
            c["calendar"][0]["title"] = ";"
        try:
            e.call("initialize",config=c)
        except ValueError:
            continue
        raise AssertionError(change)
    p = dict(secret=None,d=1)
    def panel(*args):
        return ["盘面",list(args)]
    before = panel("阶段","=","复原",";")
    stage = ["阶段","=","轮初",";"]
    row = ["角色","手下","=","学校","活",";"]
    later = panel("轮","=","2",";","阶段","=","商议",";")
    assert evidence(p,[])[3] is None
    for bad in [row[:-1], row*2, row[:3]+["撤下",";"], row[:-1]+["多",";"],
                row[:3]+["未知","活",";"],stage]:
        try:
            evidence(p,[before,panel(*stage,*bad),later])
        except ValueError:
            continue
        raise AssertionError("畸形行")
    try:
        evidence(p,[later])
    except ValueError:
        pass
    else:
        raise AssertionError("缺首次复原")
    # 故障见证：整行丢失仍可通过局部语法，不能用本函数认证来源。
    assert not evidence(p,[before,panel(*stage,*row),later])[-1]
    assert evidence(p,[before,panel(*stage),later])[-1]
    print("制作拒绝4，盘差拒绝7，完整行丢失可误判（人为故障）")


def main():
    for path, expected in [(EXE,replay.digest),(EXE.with_name("status.exe"),
            "cd1001dfcf822dfe876325c07f08fc269bc36200f7c28eea8c38a167313ad6c9")]:
        with path.open("rb") as stream:
            assert hashlib.file_digest(stream,"sha256").hexdigest() == expected
    e = Engine()
    try:
        faults(e)
        print("路径 末轮 后轮可证 私选 同观表决 自动")
        for name,c,m in samples():
            check(e,name,c,m)
    finally:
        e.close()
    for a,b in [(("手下",1),("手下",2)),(("手下",57),("手下",58)),
                (("代行1",40),("代行1",44)),(("代行1",44),("代行2",44))]:
        x,y = pairs[a],pairs[b]
        assert x[:3] == y[:3] and x[3] != y[3]
        if a[0] == "手下":
            assert (x[4] == y[4]) == (a[1] == 1)
    x,y = pairs["乙",2],pairs["乙换角",2]
    assert x[:3] == y[:3] and x[3] != y[3]
    print("成对通过",dict(stats))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("复核需要断言")
    main()

