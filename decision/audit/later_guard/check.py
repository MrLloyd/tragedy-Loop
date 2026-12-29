"""独立验收。仅复用制作和输入，不把日志、票据、策略字节写盘。"""
import hashlib
import json
import sys
from collections import Counter
from copy import deepcopy
from pathlib import Path
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[2]))
from decision.audit import replay
from decision.visibility.planning import PlanningSession
from preview.native import Engine, EXE

H = list("012")
ALL = ["J", *H]
VERSION = "931c8fd1c8f11c7343ee024d41d5c6e35feb13c9b4d17411b91776fe335bf5fe"
STATUS = "cd1001dfcf822dfe876325c07f08fc269bc36200f7c28eea8c38a167313ad6c9"
stats = Counter()
classes = {}
boards = ["医院", "神社", "都市", "学校"]


def encode(x):
    return json.dumps(x, ensure_ascii=False, sort_keys=True, separators=(",", ":")).encode()


def area(z):
    return dict(pick=dict(group=["J"], arg=dict(area=dict(z=z))))


def card(name, origin=None):
    return dict(name=name, origin=origin, sources=[], role=dict(front="平民", back=None))


def paths():
    vote = replay.fs([2])[1][1]
    for talk in (0, 1):
        for hand in (False, True):
            for d in (1, 0):
                c, m = replay.fs([2, 1], d)
                c["talk"] = talk
                c["calendar"][0]["note"] = "角色 手下 = 医院 活 ;\n阶段 = 商议 ;"
                if hand:
                    c["roster"].append(card("手下"))
                    for i in (10+d, 1):
                        m.insert(i, area("学校"))
                yield f"基础{talk}{int(hand)}{d}", c, m
    for name, c, m, _ in replay.fixtures():
        if name in ("己", "癸转", "乙", "乙换角"):
            yield name, c, m
            if name in ("己", "癸转"):
                c, m = deepcopy((c, m))
                c["roster"].append(card("手下"))
                if name == "癸转":
                    m.insert(9, area("都市"))
                m.insert(1, area("神社"))
                yield name+"私选", c, m
    for i, size in [(2,7),(4,7),(6,7),(8,7),(10,9),(12,9),(14,8)]:
        for hand in (False, True):
            a = deepcopy(replay.cases[i])
            c, m = a["config"], a["inputs"]
            c.update(loops=4, d=1, talk=int(hand), title="; = 角色 手下")
            c["calendar"][0]["note"] = ";"
            if hand:
                c["roster"].append(card("手下"))
            if i == 2:
                c["roster"].extend([card("转校生","学校"),card("神灵","神社"),card("临时工","都市")])
                c["extra"].update(day=1, loop=2)
            if i == 6:
                c["calendar"][0]["title"] = "轮 ; 角色 手下 = 学校 活 ;"
            if i == 10:
                c["roster"].append(card("UP主","远方"))
            moves = m[:1]
            for j, z in enumerate(["都市","都市","医院","学校"]):
                if hand:
                    moves.append(area(z))
                if j == (3 if i <= 8 else 1):
                    break
                moves.extend([vote, *m[1:size+1]])
            if i == 4 and not hand:
                # 每轮复用同一输入模板，单独替换第二轮一项。
                moves[13] = deepcopy(moves[13])
                moves[13]["pick"]["arg"]["play"]["cards"] = [["希望+1",1]]
            yield c["m"]+str(int(hand)), c, moves
    for name in "庚辛壬":
        a, b = map(json.loads,(HERE.parent/"special"/(name+".jsonl")).read_bytes().splitlines())
        yield name, a["config"], [x for x in b["labels"] if x != "auto"]


def predict(first, public, author):
    # 按完整消息边界取阶段事件列，首轮角色集合在轮初封存。
    stages = ["开局"]
    rounds = [1]
    leader = False
    first_cards = None
    for kind, args in public:
        if kind != "盘面":
            continue
        cards = set()
        row = []
        for t in args:
            if t != ";":
                row.append(t)
                continue
            match row:
                case ["阶段","=",v]:
                    stages.append(v)
                case ["轮","=",v]:
                    rounds.append(int(v))
                case ["队长","=",_]:
                    leader = True
                case ["角色",key,"=",_, "活"]:
                    cards.add(key)
            row = []
        assert not row
        if stages[-1] == "轮初" and first_cards is None:
            assert stages[-2] == "复原" and rounds == [1]
            first_cards = cards
    r = len(rounds)
    assert rounds == list(range(1,r+1))
    stage = stages[-1]
    assert r == 1 or first_cards is not None
    joint = stage == "商议" and first["d"] == 1 and (
        r == 1 or "手下" not in first_cards)
    has = any(x["name"] == "手下" for x in author["initial"]["secret"]["roster"])
    n = sum(k == "初区" for k,_ in author["messages"])
    pending = has and n == r-1 and (
        (r == 1 and leader and stage == "开局") or (r > 1 and stage == "商议"))
    return r, stage, first_cards, joint, pending, n


def projection(e, h, log):
    views = {s:e.call("observe", id=h, seat=s) for s in ALL}
    p = views["0"]["initial"]
    assert p["secret"] is None and all(dict(v["initial"],secret=None)==p for v in views.values())
    public, actions, groups = [], [], []
    received = {s:[] for s in ALL}
    for edge in log:
        label = edge["label"]
        if isinstance(label,dict) and label.get("pick",{}).get("group")==["J"]:
            actions.append([len(received["J"]),label["pick"]["arg"]])
        counts = Counter()
        for m in edge["messages"]:
            item = [m["kind"], m["args"]]
            if set(m["audience"]) == set(ALL):
                public.append(item)
            for s in m["audience"]:
                received[s].append(item)
                counts[s] += item[0] == "选择"
        if any(counts.values()):
            groups.append([counts[s] for s in ALL])
    assert all(received[s]==views[s]["messages"] for s in ALL)
    joint = [g[1:] for g in groups if any(g[1:])]
    assert e.call("observeGrouped",id=h,audience="joint",authorized=True) == dict(
        views=[views[s] for s in H], choiceGroups=joint)
    j = views["J"]
    jgroups = [[g[0]] for g in groups if g[0]]
    return p, public, j, jgroups, actions, encode([p,public,[views[s] for s in H],joint])


def batch(scope, first, messages, task, groups=(), actions=()):
    return encode(dict(scope=scope,initial=first,messages=messages,task=task,
                       settings=[VERSION,"投影1","输入1","无分布",0,0],
                       groups=groups,actions=actions))


def closed(s,t,seat):
    assert s.inputs(t,seat) is None and s.deliver(t,seat) is None


def lifecycle(e,h,s,f):
    t = s.select(f,"0")
    fresh = PlanningSession.offline(e)
    other = fresh.refresh(h)
    u = fresh.select(other,"0")
    closed(fresh,t,"0")
    closed(s,u,"0")
    assert s.inputs(t,"0")==fresh.inputs(u,"0")
    assert s.review(h)==f and s.inputs(t,"0")
    assert s.select(other,"0") is None
    closed(s,t,"0")
    t = s.select(f,"0")
    s.close()
    restored = s.refresh(h)
    assert restored == f and restored is not f
    assert all(a is b for a,b in zip(f.payloads,restored.payloads,strict=True))
    closed(s,t,"0")
    assert not s.select(f,"0")
    for method in (s.refresh,s.review):
        f = s.refresh(h)
        t = s.select(f,"0")
        assert t
        try:
            method(99999999)
        except ValueError:
            closed(s,t,"0")
            assert not s.select(f,"0")
        else:
            raise AssertionError("无效句柄未拒绝")
    fresh.close()
    stats["恢复与异常组"] += 1


def damage(s,h,mode):
    # 仅在验收进程内变换同句柄查询副本。真域保持原样。
    real = s._query
    data = real("state",h)
    msgs = [m for edge in data["log"] for m in edge["messages"]]
    if mode in ("删行","同步删行"):
        row = ["角色","手下","=","学校","活",";"]
        a = next(m["args"] for m in msgs if m["kind"]=="盘面" and "手下" in m["args"])
        i = next(i for i in range(len(a)) if a[i:i+6]==row)
        del a[i:i+6]
    elif mode in ("错众","同步错众"):
        next(m for m in msgs if m["kind"]=="初区")["audience"] = ALL
    elif mode == "重复键":
        a = next(m["args"] for m in msgs if m["kind"]=="盘面")
        a.extend(a[:a.index(";")+1])

    def altered(op,handle,**kw):
        if op == "state":
            return data
        result = real(op,handle,**kw)
        if op=="observe" and mode not in ("删行","错众"):
            result["messages"] = [[m["kind"],m["args"]] for m in msgs if kw["seat"] in m["audience"]]
        if op=="domain" and mode=="缺表决":
            result["labels"].pop()
        return result

    root = s.refresh(h)
    t = s.select(root,"0")
    with patch.object(s,"_query",altered):
        try:
            bad = s.review(h)
        except ValueError:
            assert mode in ("删行","错众","重复键","缺表决")
            closed(s,t,"0")
            assert not s.select(root,"0")
        else:
            assert mode.startswith("同步") and bad.payloads
            f = s.refresh(h)
            for seat in H:
                b = s.inputs(s.select(f,seat),seat)
                assert b and any(k=="初区" for k,_ in json.loads(b[0])["messages"]) == (mode=="同步错众")
    s.close()
    stats["故障_"+mode] += 1


def check(e,name,c,moves):
    start = h = e.call("initialize",config=c)["id"]
    s = PlanningSession.offline(e)
    last = old = None
    previous = 0
    saved = None
    for move in [None,*moves]:
        if move:
            s.close()
            run = e.call("expand",id=h,labels=[move])
            assert run["labels"] == [move]+["auto"]*(len(run["labels"])-1)
            h = run["result"]["id"]
        state = e.call("state",id=h)
        log = state["log"]
        p,pub,j,jg,act,hkey = projection(e,h,log)
        assert j["initial"]["secret"]["roster"] == c["roster"]
        r,stage,cards,vote,pending,n = predict(p,pub,j)
        later = stage=="商议" and r>1
        pair = later and p["d"]==1 and not pending and not vote
        if pair:
            assert last and last[0]==hkey and last[1]!=j and last[2]==n-1
            assert len(log)==previous+1
            stats["私选同观对"] += 1
        for key,value in [(encode([p,pub]),vote),(encode([p,pub,j,jg,act]),pending)]:
            assert classes.setdefault(key,value)==value

        # 到这里才看真实控制。即使实际可表决，也不得扩大预测的公开类。
        menu = e.call("domain",id=h)
        now = state["now"]
        assert menu["mode"]!="自动" and (now["loop"],now["phase"])==(r,stage)
        assert pending == (now["pc"]=="手下初区")
        if pending:
            assert menu == dict(mode="选",group=["J"],discussion=H if p["talk"] else [],
                                labels=[area(z) for z in boards])
            stats[f"初区{min(r,2)}_talk{p['talk']}"] += 1
        if cards is not None:
            assert ("手下" in cards)==any(x["name"]=="手下" for x in c["roster"])
        if vote or pair:
            assert now["pc"]=="商议" and menu==dict(mode="选",group=H,discussion=H,
                labels=[dict(pick=dict(group=H,arg=dict(vote=dict(giveUp=b)))) for b in (False,True)])
        if later:
            assert pending or vote or pair
        keys = list(dict(now["board"]["roles"]))
        assert set(e.project(now,keys)["characters"])==set(keys)
        stats["返回帧"] += 1
        stats[menu["mode"]] += 1
        for edge in log[previous:]:
            after = edge["after"]
            if after["pc"]=="分流" and c["m"]=="WM":
                stats["WM槽"+str(after["meter"])] += 1
            for msg in edge["messages"]:
                if msg["kind"]=="盘面":
                    for k in ("附着","已用","撤下","远方","神灵","转校生","除外"):
                        if k in msg["args"]:
                            stats["盘差含"+k] += 1
                if msg["kind"] in ("同时","主人公死亡"):
                    stats[msg["kind"]] += 1
        previous = len(log)
        f = s.refresh(h)
        assert f.record.author.messages==tuple((k,tuple(a)) for k,a in j["messages"])
        assert f.record.author.initial==encode(j["initial"])
        assert f.record.author.groups==tuple(map(tuple,jg))
        assert f.record.author.actions==tuple((i,encode(a)) for i,a in act)
        if old:
            closed(s,*old)
        for seat in ALL:
            t = s.select(f,seat)
            if old:
                closed(s,*old)
            old = t,seat
            b = s.inputs(t,seat)
            if vote:
                assert not s.permits(f,seat)
                if seat in H:
                    assert b == tuple(batch(x,p,pub,["轮初商议",H,None]) for x in H)
                    assert s.deliver(t,seat)==("轮初商议",tuple(H))
                    closed(s,t,"J")
                    continue
            elif not (later or pending or menu["mode"] in ("抽","终局")):
                if b and seat=="J":
                    assert b==(batch("J",j["initial"],j["messages"],["剧作家放置",["J"],"J"],jg,act),)
                if b and seat in H:
                    for v in b:
                        obj = json.loads(v)
                        assert v==batch(obj["scope"],p,pub,obj["task"])
                continue
            assert not t and not s.notice(f,seat) and not s.permits(f,seat)
            closed(s,t,seat)
        if later and vote:
            stats["后轮开放_"+p["m"]] += 1
            lifecycle(e,h,s,f)
            saved = h
            if name=="基础001":
                for mode in ("缺表决","重复键"):
                    damage(s,h,mode)
        if vote and r==1 and name=="基础011":
            for mode in ("错众","同步错众"):
                damage(s,h,mode)
        if pair and name=="基础011":
            for mode in ("删行","同步删行"):
                damage(s,h,mode)
        last = (hkey,j,n) if pending and later else None
    if name.startswith("己"):
        assert cards is None and menu["mode"]=="终局"
    if saved:
        s.close()
        # 旧合法句柄可冒充当前，宿主必须拒绝这种调用。
        restored = s.refresh(saved)
        assert s.select(restored,"0")
        if saved != h:
            stats["旧句柄可重装"] += 1
    s.close()
    stats["路径"] += 1


def main():
    if not __debug__:
        raise RuntimeError("须开启断言")
    for path,expected in [(EXE,VERSION),(EXE.with_name("status.exe"),STATUS)]:
        with path.open("rb") as stream:
            assert hashlib.file_digest(stream,"sha256").hexdigest()==expected
    for name,c,m in paths():
        print(name,flush=True)
        e = Engine()
        try:
            check(e,name,c,m)
        finally:
            e.close()
    assert stats["盘差含除外"] and stats["私选同观对"]
    print(json.dumps(stats,ensure_ascii=False,sort_keys=True,indent=2))


if __name__=="__main__":
    main()


