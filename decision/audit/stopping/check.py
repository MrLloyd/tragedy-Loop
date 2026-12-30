"""仅在可信验收进程比较全值。输出限统计、夹具名及切点。"""
import sys
from collections import Counter, defaultdict
from pathlib import Path
from copy import deepcopy

AUDIT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(AUDIT.parents[1]), str(AUDIT)]
from author_view import check as base
from decision.visibility import Session, public_task
from preview.adapter import Turn
from fold import flags

S, pack = base.S, base.pack
FLAGS = {"locked":"不可移动", "free":"取消禁行", "protection":"从者保护"}
counts = Counter()
tables = defaultdict(dict)
diff = {}
points = {}


class Probe(base.Engine):
    """截取 Turn 实际读过的响应，避免重复传输整段历史。"""
    def call(self, op, **args):
        result = super().call(op, **args)
        if op == "state":
            self.handle, self.state = args["id"], result
        return result

    def query(self, op, handle, **kw):
        if op == "state" and handle == self.handle:
            return self.state
        return self.call(op, id=handle, **kw)


def collect(field, key, value, at):
    # 每个值保留最短前缀，按最大长度、总长、路径定位取最小异值对。
    bucket = tables[field].setdefault(key, {})
    bucket[value] = min(at, bucket.get(value, at))
    for other, b in bucket.items():
        if other != value:
            x, y = sorted([bucket[value], b])
            rank = (y[0], x[0]+y[0], x, y)
            diff[field] = min(rank, diff.get(field, rank))


def cases():
    for row in base.paths():
        yield deepcopy(row)
        name, c, m, _, exact = deepcopy(row)
        if name == "癸对":
            m[1]["draw"]["order"] = "CAB"
            m[-1]["pick"]["group"] = ["0"]
            yield "换C", c, m, ["0"], exact
        if name == "双移":
            c["days"] = 6
            yield "到期", c, m, None, True


def verify(e, name, c, moves, winner, exact):
    q = e.query
    h = e.call("initialize", config=c)["id"]
    first = h
    session = Session(q)
    made = previous = None
    inputs = [m for m in moves if m != "auto"]
    i = cursor = 0
    answered = False
    stops = []
    while True:
        at = i, name
        turn = Turn(e, h, c, made)
        made = turn.made
        now, log = e.state["now"], e.state["log"]
        assert len(log) == i
        menu = q("domain", h)
        mode, group = menu["mode"], menu["group"]
        assert mode in ("选","抽","终局")
        for k in ("group","discussion"):
            assert turn.domain[k] == menu[k]
        stops.append(i)
        counts["单机"] += 1
        counts["房间"] += mode != "抽"
        counts[mode] += 1
        a = session.refresh(h)
        p, j = a.record.public, a.record.author
        task = public_task(p)
        kind = task.kind if task else None
        opened = a.status == "已核窗口"
        pc = now["pc"]
        expected = None
        if mode == "选":
            expected = {"首队长":"首队长","商议":"轮初商议" if now["loop"] == 1 else None,
                        "后手放置":"剧作家放置","整组推理":"匿名独答"}.get(pc)
            if pc in ("放置0","放置1","放置2"):
                expected = "主人公放置"
            if pc == "答题" and not answered:
                expected = "首题商议"
                answered = True
        assert (kind if kind != "后轮待核" else None) == expected, at
        assert opened == bool(expected) == bool(a.inputs), at
        counts[kind or "未开放"] += 1
        collect("公开窗口", p, (kind, opened, tuple(b for x,b in zip(a.inputs,a.payloads)
                                                if x.scope != "J")), at)
        collect("公开控制", p, (mode,tuple(group),tuple(menu["discussion"])), at)
        rows = {s:[] for s in S}
        gs = {s:[] for s in S}
        actions, public = [], []
        for edge in log:
            label = edge["label"]
            if isinstance(label,dict) and label.get("pick",{}).get("group")==["J"]:
                actions.append((len(rows["J"]),pack(label["pick"]["arg"])))
            batch = Counter()
            for msg in edge["messages"]:
                item = msg["kind"],tuple(msg["args"])
                if set(msg["audience"]) == set(S):
                    public.append(item)
                for s in msg["audience"]:
                    rows[s].append(item)
                    batch[s] += item[0]=="选择"
            for s,n in batch.items():
                if n:
                    gs[s].append((n,))
        assert tuple(public)==p.messages and tuple(actions)==j.actions
        assert tuple(rows["J"])==j.messages and tuple(gs["J"])==j.groups
        for s in S:
            panel = turn.panel(viewer=s if s=="J" else int(s))
            assert ("characters" in panel)==(s=="J")
            assert set(panel["private"])=={s}
            obs = q("observe",h,seat=s)
            assert pack(obs["messages"])==pack(rows[s])
            assert pack(obs["initial"])==(j if s=="J" else p).initial
            key = (s,p,j) if s=="J" else (s,p,tuple(rows[s]),tuple(gs[s]))
            notice = session.notice(a,s)
            permit = session.permits(a,s)
            assert not session.notice(previous,s) and not session.permits(previous,s)
            target = group if expected != "主人公放置" or not c["talk"] else list("012")
            assert notice == (expected if s in target else None)
            assert permit == (s in group and expected in ("匿名独答","主人公放置","剧作家放置"))
            collect("本人投递",key,(notice,permit),at)
            collect("本人控制",key,s in group,at)
            if s!="J":
                collect("公开定席通知",(s,p),(notice,permit),at)
        previous = a
        for x,b in zip(a.inputs,a.payloads):
            assert x.view == (j if x.scope=="J" else p) and b==x.encode()
        chars = turn.panel(viewer="J")["characters"]
        recovered, cells = base.recover(base.json.loads(j.initial)["secret"],j.messages)
        assert recovered.keys()==chars.keys()
        for person, fields in recovered.items():
            assert all(chars[person][k]==v for k,v in fields.items())
            assert chars[person]["made"]==base.made_from(c).get(person)
            counts["角色"] += 1
        rebuilt = flags(j,base.recover)
        for k,title in FLAGS.items():
            assert rebuilt[k] == set(now["limits"][k]), (at,k)
            shown = frozenset(a for a,v in chars.items() if title in v["flags"])
            assert shown==frozenset(now["limits"][k]).intersection(chars)
            collect(k,(p,j),shown,at)
            counts[k] += bool(shown)
        points[name,i] = (p,j,opened,tuple(group))
        if cursor < len(inputs):
            label = inputs[cursor]
            cursor += 1
        elif name=="到期" and now["day"]==5 and not turn.winner:
            label = q("page",h,offset=0,size=1)[0]
        else:
            break
        run = q("expand",h,labels=[label])
        assert run["labels"] == [label]+["auto"]*(len(run["labels"])-1)
        i += len(run["labels"])
        h = run["result"]["id"]
    if winner:
        assert turn.winner==winner
    if exact:
        assert [edge["label"] for edge in log[:len(moves)]]==moves
    back = session.review(first)
    assert back.record.public==points[name,0][0]
    assert all(not session.notice(back,s) and session.notice(a,s)==a.notice(s) for s in S)
    for n,k in [(50,"free"),(170,"protection")]:
        if name != ("壬" if n==50 else "双移"):
            continue
        left,right = max(t for t in stops if t<n),min(t for t in stops if t>n+1)
        assert n not in stops and n+1 not in stops
        edge = log[n]
        assert edge["label"]=="auto" and not edge["messages"]
        before = q("replay",first,labels=moves[:n])["id"]
        after = q("step",before,label="auto")["id"]
        aa,bb = session.review(before),session.review(after)
        assert aa.record.author==bb.record.author and aa.record.public==bb.record.public
        assert not aa.inputs and not bb.inputs
        for handle,t in [(before,n),(after,n+1)]:
            assert q("domain",handle)["mode"]=="自动"
            assert q("state",handle)["now"]==log[t-1]["after"]
            assert q("observe",handle,seat="J")==q("observe",h,seat="J",length=t)
        def members(t):
            return set(log[t-1]["after"]["limits"][k])
        assert members(left)==members(n) and members(n+1)==members(right)
        assert len(members(n)^members(n+1))==1
        assert points[name,left][0]!=points[name,right][0]
        assert points[name,left][1]!=points[name,right][1]
        print(name,k,left,n,n+1,right,flush=True)
    if name in ("到期","壬","双移"):
        for k in FLAGS:
            changes = []
            last = set()
            for t,edge in enumerate(log,1):
                current = set(edge["after"]["limits"][k])
                if current!=last:
                    changes.append((t,len(current)))
                last=current
            if changes:
                print(name,k,"变化点与人数",changes,flush=True)
            if name=="到期" and k=="locked":
                assert changes and changes[-1][1]==0 and now["day"]==6
            if name=="壬" and k=="free":
                assert changes[-1][1]==0 and now["loop"]>1
    counts["路径"] += 1


def main():
    base.prepare()
    for case in sorted(cases(),key=lambda r:r[0] not in ("到期","双移","壬","癸转","手下")):
        e = Probe()
        try:
            verify(e,*case)
        finally:
            e.close()
    assert points["手下",57][0]==points["手下",58][0]
    assert points["手下",57][3]!=points["手下",58][3]
    assert points["癸转",97][0]==points["换C",97][0]
    assert points["癸转",97][3]!=points["换C",97][3]
    assert points["代行1",40][0]==points["代行1",44][0]
    assert points["手下",2][0]!=points["手下",3][0]
    assert points["手下",3][2] and not points["手下",2][2]
    assert not points["手下",57][2] and not points["手下",58][2]
    assert points["代行1",40][3]!=points["代行1",44][3]
    print(dict(counts))
    for k,table in tables.items():
        print(k,"类",len(table),"重复数",counts["单机"]*(4 if k.startswith("本人") else 3 if k=="公开定席通知" else 1)-len(table),
              "分歧类",sum(len(b)>1 for b in table.values()),"最短",diff.get(k,())[2:])
    assert set(diff)=={"公开控制","本人控制","公开定席通知"}


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("须开启断言")
    main()



