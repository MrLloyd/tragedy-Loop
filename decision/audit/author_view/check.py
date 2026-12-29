"""仅限离线可信验收。输出只含路径名、统计和差异类别。"""
import hashlib
import json
import re
import runpy
import sys
from collections import Counter
from copy import deepcopy
from pathlib import Path

AUDIT = Path(__file__).resolve().parents[1]
ROOT = AUDIT.parents[1]
sys.path[:0] = [str(ROOT), str(AUDIT)]
import replay as r
from special.check import baseline
from preview.native import Engine
from lean.audit.algebra.recalc import fixture
from decision.visibility import _project
from lean.audit.algebra.review_flow import constraints, casting, day, hand, play, pick, card

S = r.seats
stats, nodes = Counter(), Counter()
classes, witnesses, traces = {}, {}, {}
traits = {}


def prepare():
    baseline()
    for path, expected in [
        (r.exe.with_name("status.exe"), "cd1001dfcf822dfe876325c07f08fc269bc36200f7c28eea8c38a167313ad6c9"),
        (ROOT/"preview/status.lean", "5edd4abec171b53669dd212d56edddf3b60636a02ce8173593f114de0a42ef79")]:
        with path.open("rb") as f:
            assert hashlib.file_digest(f, "sha256").hexdigest() == expected
    for line in (ROOT/"lean/Rules/Constants.lean").read_text("utf8").splitlines():
        match = re.search(r'\.key "模组" "([^"]+)".*?\.key "身份" "([^"]+)"', line)
        if match and '"身份号"' in line:
            traits[match.groups()] = set(re.findall(r'\.key "特性" "([^"]+)"', line))
    assert len({m for m, _ in traits}) == 9


def directed():
    a = next(c for n,c,_ in constraints() if n == "AHR 空面")
    a["calendar"] = [day("AHR",1,"冲动杀人","男学生")]
    moves = hand("医院")[:8]
    moves[2] = play("J", ["不安+1","密谋+2","横向移动"], ["男学生","医院","神社"])
    moves[3] = play("0", ["不安+1"], ["男学生"])
    def choose(name, target):
        return pick("J","choice",name=name,args=["J",target,";"])
    yield "死时",a,moves+[choose("事件参数","女学生"),choose("死亡后续","男学生")],None,False
    b = next(c for n,c,_ in casting() if n == "HSA.R7独立")
    b["calendar"] = [day("HSA",9,"诅咒活化","医院")]
    b["roster"].append(card("UP主","平民","远方"))
    yield "附身",b,moves[:2]+[play("J", ["不安+1","密谋+2","横向移动"], ["学校","医院","神社"])]+hand("医院")[3:8]+[choose("地缚","医生"),choose("强制","女学生")],None,False


def paths():
    yield from directed()
    c, moves = fixture("events",99)
    # 交换代行指派，目标一致。核查同一人由第一槽换到第二槽。
    for index in (135,139):
        args = moves[index]["pick"]["arg"]["choice"]["args"]
        assert len(args) == 6
        args[:] = args[3:] + args[:3]
    yield "LL换槽", c, moves, None, True
    c, moves = fixture("outside-five",29)
    moves[39] = pick("J","choice",name="事件参数",args=["J","医生",";"])
    yield "童谣", c, moves[:48], None, True
    extra = runpy.run_path(str(AUDIT/"coverage/check.py"))["cases"]
    for name, c, moves, win in (*r.fixtures(), *extra()):
        yield name, c, moves, win, False
    c, moves = r.fs([1])
    c["talk"] = 1
    moves[0]["pick"]["arg"]["leader"]["i"] = 2
    for i, s in zip((4, 5, 6, 9), "2012"):
        moves[i]["pick"]["group"] = [s]
    yield "转队", c, moves, r.H, False
    changed = deepcopy(moves)
    changed[3]["pick"]["arg"]["play"]["targets"] = ["神社", "学校", "医生"]
    yield "换暗牌", c, changed, r.H, False
    for name, win in zip("庚辛壬", [["J"], r.H, ["0"]]):
        init, replay = map(json.loads, (AUDIT/"special"/(name+".jsonl")).read_bytes().splitlines())
        yield name, init["config"], replay["labels"], win, True
    for name, first, start in [("MZ", 1, 133), ("LL", 85, 135)]:
        for mode in ("先后", "反序", "齐参"):
            c, moves = fixture("events", first + (14 if mode == "齐参" else 0))
            if mode == "反序":
                indices = [i for i in range(start, len(moves)) if moves[i] != "auto"]
                half = len(indices)//2
                for a, b in zip(indices[:half], indices[half:], strict=True):
                    moves[a], moves[b] = moves[b], moves[a]
            yield name+mode, c, moves, None, True
    for name, src, line, n in [("五强制", "events", 141, 77),
                               ("孤守", "outside-observations", 53, 41),
                               ("双移", "outside-move", 1, 224),
                               ("双参", "after-placement", 43, 175)]:
        c, moves = fixture(src, line)
        if name == "孤守":
            moves[40] = dict(pick=dict(group=r.H, arg=dict(choice=dict(name="跟随", args=["大人物"]))))
        yield name, c, moves[:n], None, True


def made_from(c):
    assigned = {a["name"]: a.get("role") for a in c["roster"]}
    if "模仿犯" in assigned:
        assigned["模仿犯"] = assigned[c["extra"]["copy"]]
    if c["m"] == "BTX+" and c["extra"]["t"]:
        assigned[c["extra"]["t"]] = dict(front="因果残片", back=None)
    return {a: face or dict(front="平民", back=None) for a, face in assigned.items()}


def recover(c, messages):
    # 独立从空盘折叠，不读当前状态、标签、句柄、其他席或历史长度。
    roles = {a: f["front"] for a, f in made_from(c).items()}
    if "临时工" in roles:
        roles["临时工？"] = roles["临时工"]
    cells = {}
    for k, args in messages:
        if k == "身份变化":
            roles.update(zip(args[::2], args[1::2], strict=True))
        if k == "盘面":
            i = 0
            while i < len(args):
                j = args.index("=", i)
                end = args.index(";", j)
                key, val = tuple(args[i:j]), args[j+1:end]
                if tuple(val) == ("撤下",):
                    cells.pop(key, None)
                else:
                    cells[key] = val
                i = end+1
    result = {}
    for a, role in roles.items():
        def number(t):
            return int(cells.get(("实物", a, t), ["0"])[0])
        z, life = cells.get(("角色", a), ["候场", "活"])
        live = life == "活" and z in ("医院", "神社", "都市", "学校", "远方")
        base = traits.get((c["m"], role), set())
        yes = (any(t.endswith("无视友好") for t in base) or number("绝") > 0
               or (role == "纸老虎" and number("不安")+number("绝") >= 2)
               or (role == "密钥" and "LL.R9" in c["x"]))
        result[a] = dict(role=role, live=live, ignore=number("希") == 0 and yes)
    return result, cells


def split(rows, groups):
    receipts = [args for k, args in rows if k == "选择"]
    batches = []
    i = 0
    for n, in groups:
        assert n > 0 and i+n <= len(receipts)
        batches.append(receipts[i:i+n])
        i += n
    assert i == len(receipts)
    return batches


def verify_edge(edge, pc):
    p = edge["label"].get("pick") if isinstance(edge["label"], dict) else None
    ch = p["arg"].get("choice", {}) if p else {}
    name = ch.get("name")
    got = [(m["audience"], m["args"]) for m in edge["messages"] if m["kind"] == "选择"]
    if name in ("强制", "事件参数", "地缚", "死亡后续"):
        parts, buf = [], []
        for value in ch["args"]:
            if value == ";":
                assert buf and buf[0] in S
                parts.append(([buf[0]], buf[1:]))
                buf = []
            else:
                buf.append(value)
        assert not buf and parts == got and set(p["group"]) == {s for [s], _ in parts}
        nodes[pc.split("/")[0], name, len(parts), len(p["group"])] += 1
    elif name == "孤守":
        assert got == [(p["group"], ch["args"])]  # 本样本只有一个非空分量
        nodes[pc, name, 1, 1] += 1
    elif name == "禁密":
        assert got == [(["J"], ch["args"])]
        stats["禁密整列"] += 1
    if not p:
        assert not got
    field = {"五强制":"jointChoice", "九参数":"duskChoice", "九强制":"duskChoice",
             "七段":"eventSelected"}.get(pc.split("/")[0])
    if field and name in ("事件参数","孤守","强制","地缚"):
        frozen = [pair for pair, _ in edge["after"][field]]
        assert [(who,args) for who,args in frozen if who] == got
        assert all((len(who)==1 and who[0] in S) or (not who and not args)
                   for who,args in frozen)
        stats["齐参中自动项"] += sum(not who for who,_ in frozen)
    return got


def pack(x):
    return json.dumps(x, ensure_ascii=False, sort_keys=True, separators=(",", ":")).encode()


def check(e, name, config, moves, win, exact):
    def q(op, id=0, **kw):
        return e.call(op, id=id, **kw)
    h = q("initialize", config=config)["id"]
    if exact:
        end = q("replay", h, labels=moves)["id"]
    else:
        run = q("expand", h, labels=moves)
        end, moves = run["result"]["id"], run["labels"]
    if win:
        assert q("outcome", end) == win
        stats["整局"] += 1
    init = {s: q("observe", h, seat=s)["initial"] for s in S}
    c = init["J"]["secret"]
    assert all(init[s] == dict(init["J"], secret=None) for s in r.H)
    made = made_from(c)
    now = q("state", h)["now"]
    assert made == {a: dict(now["board"]["roles"])[a] for a in made}
    rows, gs, batches = ({s: [] for s in S} for _ in range(3))
    public, acts, log, trace = [], [], [], []
    for i in range(len(moves)+1):
        point = name, i
        stats["切点"] += 1
        obs = {s: q("observe", h, seat=s) for s in S}
        def prefix(op, handle, **kw):
            assert handle == h
            if op == "state":
                return {"log": log}
            assert op == "observe"
            return obs[kw["seat"]]
        record = _project(prefix, h)
        view = record.author
        assert view.initial == pack(init["J"]) and pack(view.messages) == pack(rows["J"])
        assert pack(view.groups) == pack(gs["J"]) and list(view.actions) == acts
        assert pack(record.public.messages) == pack(public)
        expected, cells = recover(json.loads(view.initial)["secret"], view.messages)
        faces = dict(now["board"]["roles"])
        actual = e.project(now, list(faces))["characters"]
        assert actual.keys() == expected.keys()
        for a in actual:
            for field in ("role", "ignore", "live"):
                assert actual[a][field] == expected[a][field], (point, field)
            stats["角色"] += 1
            stats["有效无视"] += actual[a]["ignore"]
        board = now["board"]
        assert len(dict((tuple(k), v) for k,v in board["tokens"])) == len(board["tokens"])
        tokens = {tuple(k): v for k,v in board["tokens"] if v}
        assert tokens == {k[1:]: int(v[0]) for k,v in cells.items() if k[0] == "实物"}
        shown = {k[1]: v[0] for k,v in cells.items() if k[0] == "角色"}
        assert shown == dict(board["loc"])
        assert {k[1] for k,v in cells.items() if k[0]=="角色" and v[1]=="死"} == set(board["dead"])
        stats["公示位置异于冻结位置"] += shown != dict(now["loc"])
        extra = {k: frozenset(now["limits"][k]) for k in ("locked","free","protection")}
        extra.update(loc=pack(shown), dead=frozenset(board["dead"]), tokens=frozenset(tokens.items()))
        extra["身份查询"] = pack(actual)
        control = q("domain", h)["group"] if i == len(moves) else (
            moves[i].get("pick",{}).get("group",[]) if isinstance(moves[i],dict) else [])
        keys = {}
        for s in S:
            assert obs[s] == dict(initial=init[s], messages=rows[s])
            if s == "J":
                assert obs[s] == q("observe", end, length=i, seat=s)
            else:
                assert q("observeGrouped", end, length=i, audience=s) == dict(
                    views=[obs[s]], choiceGroups=gs[s])
            assert split(rows[s], gs[s]) == batches[s]
            key = (s, pack([obs[s], gs[s], public]), tuple(acts) if s=="J" else ())
            keys[s] = key
            values = dict(本人控制=s in control)
            if s == "J":
                values.update(extra)
            if i and trace[-1][0][s] == key and s == "J":
                for k in extra:
                    if extra[k] != prior[k]:
                        witnesses.setdefault((s, k+"相邻"), ((name,i-1),point))
            old, at = classes.setdefault(key, (values, point))
            for k in values:
                if values[k] != old[k]:
                    witnesses.setdefault((s,k), (at, point))
                    assert k != "身份查询"
        prior = extra
        trace.append((keys, pack(public), pack(gs), pack(rows)))
        if i == len(moves):
            break
        label = moves[i]
        p = label.get("pick") if isinstance(label, dict) else None
        if p and p["group"] == ["J"]:
            acts.append((len(rows["J"]), pack(p["arg"])))
        step = q("step", h, label=label)
        h, edge = step["id"], step["entry"]
        assert edge["label"] == label
        got = verify_edge(edge, now["pc"])
        log.append(dict(label=label, messages=edge["messages"]))
        now = edge["after"]
        for m in edge["messages"]:
            row = [m["kind"], m["args"]]
            if m["kind"] == "身份变化":
                assert m["audience"] == ["J"]
                stats["变化对"] += len(m["args"])//2
            if m["audience"] == S:
                public.append(row)
            for s in m["audience"]:
                rows[s].append(row)
        for s in S:
            part = [a for audience, a in got if s in audience]
            if part:
                gs[s].append([len(part)])
                batches[s].append(part)
    assert q("state", end)["now"] == now
    traces[name] = trace
    print(name, len(trace), flush=True)


def main():
    prepare()
    for args in paths():
        e = Engine()
        try:
            check(e, *args)
        finally:
            e.close()
    t = traces
    for i in range(13,17):
        a,b = t["转队"][i], t["换暗牌"][i]
        assert [s for s in S if a[0][s] != b[0][s]] == ["J"]
    assert t["转队"][17][1] != t["换暗牌"][17][1]
    assert t["代行1"][44][0]["1"] == t["代行2"][44][0]["1"]
    assert t["手下"][1][0] == t["手下"][2][0]
    for m, s in [("MZ","2"), ("LL","0")]:
        a,b,d = [t[m+k][-1] for k in ("先后","反序","齐参")]
        assert json.loads(a[3])[s] == json.loads(d[3])[s]
        if m == "MZ":
            assert json.loads(a[2])[s] != json.loads(d[2])[s]
            assert json.loads(a[3])[s] != json.loads(b[3])[s]
        else:
            for seat in "01":
                assert a[0][seat] == b[0][seat] == d[0][seat]
    assert [s for s in S if t["LL齐参"][-1][0][s] != t["LL换槽"][-1][0][s]] == ["J"]
    assert stats["变化对"] and any(n>1 and g>1 for _,_,n,g in nodes)
    print("路径", len(t), "逐席类", len(classes), "席次", 4*stats["切点"])
    print(dict(stats))
    for key, n in sorted(nodes.items()):
        print("节点、类别、分量数、控制席数、次数", *key, n)
    for k, pair in sorted(witnesses.items()):
        print("同观异值", *k, *pair)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("须开启断言")
    main()
