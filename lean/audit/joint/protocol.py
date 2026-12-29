"""用正式 forward 生成观察，再独立重放 protagonist 公布的候选。"""
from __future__ import annotations

import argparse
from contextlib import contextmanager
from copy import deepcopy
import hashlib
import json
from pathlib import Path
from subprocess import PIPE, Popen
from threading import Timer


HERE = Path(__file__).resolve().parent
LEAN = HERE.parents[1]
SEATS = ("0", "1", "2")
AUDIENCES = (*SEATS, "joint")
FIXTURES = HERE / "fixtures"


def digest(obj):
    return hashlib.sha256(json.dumps(obj, ensure_ascii=False, sort_keys=True,
                                     separators=(",", ":")).encode()).hexdigest()


@contextmanager
def client(exe, cwd, env, *, oracle=False):
    with Popen([exe], cwd=cwd, env=env, stdin=PIPE, stdout=PIPE, encoding="utf8") as p:
        def send(req):
            wire = req if isinstance(req, str) else json.dumps(req, ensure_ascii=False)
            assert "\n" not in wire and "\r" not in wire
            timer = Timer(180, p.kill)
            timer.start()
            try:
                print(wire, file=p.stdin, flush=True)
                line = p.stdout.readline()
                assert line, f"{exe.name} 无响应或单次超时，测试失败"
                reply = json.loads(line)
            finally:
                timer.cancel()
            if oracle:
                assert set(reply) == {"ok"}, (req.get("op"), reply)
                return reply["ok"]
            assert reply["status"] in ("partial", "contradiction", "invalid", "outOfScope", "failed", "recorded")
            assert not set(reply).intersection(("state", "log", "labels", "replay", "config", "views"))
            if reply["status"] != "partial":
                assert not reply.get("results"), reply
            else:
                assert reply.get("complete") is False, reply
            return reply
        yield send
        p.stdin.close()
        assert p.wait(timeout=10) == 0


def message(m):
    kind, args = m
    if kind == "盘面":
        rows = []
        rest = []
        for token in args:
            if token == ";":
                assert "=" in rest
                if rest[0] == "标志":
                    rest = rest[:3] + sorted(rest[3:])
                rows.append(tuple(rest))
                rest = []
            else:
                rest.append(token)
        assert not rest and rows
        return kind, sorted(rows)
    if kind in ("手牌", "复原"):
        return kind, sorted(zip(args[::2], args[1::2], strict=True))
    if kind in ("终局", "资格", "同身份"):
        return kind, sorted(args)
    return kind, args


def canonical(v):
    hd = v["initial"]
    assert hd["secret"] is None
    return dict(hd, calendar=sorted(hd["calendar"])), list(map(message, v["messages"]))


def read_views(oracle, c, labels):
    h = oracle(dict(op="initialize", config=c))["id"]
    h = oracle(dict(op="replay", id=h, labels=labels))["id"]
    return [oracle(dict(op="observe", seat=i, id=h)) for i in SEATS]


def prefix(views, n):
    return [dict(initial=v["initial"], messages=v["messages"][:n]) for v in views]


def select(views, audience):
    return views if audience == "joint" else [views[int(audience)]]


def request(views, audience, work=1, version=None):
    req = dict(op="open", audience=audience, views=select(views, audience), work=work)
    if audience == "joint":
        req["authorized"] = True
        req["views"] = [dict(v, seat=i) for i, v in zip(SEATS, views, strict=True)]
    if version is not None:
        req.update(op="append", version=version)
    return req


def more(version=1, work=1):
    return dict(op="more", version=version, work=work)


def unpack(s):
    """按字符数解开游戏键。检查长度规范和分隔，而非只比较哈希值。"""
    out = []
    while s:
        size, colon, body = s.partition(":")
        assert colon and size.isascii() and size.isdecimal()
        n = int(size)
        assert str(n) == size and n <= len(body)
        out.append(body[:n])
        s = body[n:]
    return out


def atoms(encoded):
    def decode(a):
        if a == "_":
            return None
        if a.startswith("s"):
            return a[1:]
        assert a.startswith("n") and a[1:].isdigit()
        return int(a[1:])
    return [decode(x) for x in unpack(encoded)]


def check_key(key, c):
    def fields(row, names):
        return [row.get(k) for k in names.split()]
    head, x, extra, dates, roster = unpack(key)
    assert atoms(head) == fields(c, "m seats talk special loops days d y")
    assert atoms(x) == c["x"]
    assert atoms(extra) == fields(c["extra"], "b t added copy territory limit loop day y2")
    assert sorted(map(atoms, unpack(dates))) == sorted(
        fields(row, "day title note event actor") for row in c["calendar"])
    original = {row["name"]: row for row in c["roster"]}
    seen = set()
    for coded in unpack(roster):
        identity, roles, source = unpack(coded)
        name, origin = atoms(identity)
        assert name not in seen
        seen.add(name)
        row = original[name]
        assert row.get("origin") == origin
        assert fields(row["role"] or {}, "front back") == atoms(roles)
        bags = {tuple(sorted(map(tuple, other["sources"]))) for other in original.values()
                if other["role"] == row["role"] and other["sources"]}
        assert sorted(map(atoms, unpack(source))) == (sorted(row["sources"]) if len(bags) > 1 else [])
    assert seen == set(original)
    assert c["title"] == "" and all(item["secret"] == "" for item in c["calendar"])


def expect(reply, status, version=None):
    assert reply["status"] == status, (status, str(reply)[:300])
    if version is not None:
        assert reply["version"] == version
    if status == "partial":
        assert type(reply["results"]) is list
    return reply


def collect(send, oracle, req, labels, *, cap=16384):
    """测试工作量有上限，超过即失败，不把空片段作为成功。"""
    version = req.get("version", 0) + 1
    work = req["work"]
    reply = expect(send(req), "partial", version)
    while not reply["results"] and work < cap:
        step = min(work, 128, cap - work)
        work += step
        reply = expect(send(more(version, step)), "partial", version)
    assert reply["results"], (req["audience"], req["views"][0]["initial"]["m"], work, "未获得解")
    keys = set()
    swapped = None
    for item in reply["results"]:
        assert set(item) == {"candidate", "key"}
        c, key = item["candidate"], item["key"]
        assert key not in keys
        keys.add(key)
        check_key(key, c)
        actual = select(read_views(oracle, c, labels), req["audience"])
        assert list(map(canonical, actual)) == list(map(canonical, req["views"]))
        if c["m"] == "LL" and req["audience"] in SEATS:
            seat = int(req["audience"])
            swapped = ("ACB", "CBA", "BAC")[seat]
            hidden = read_views(oracle, c, kickoff(c, swapped))
            assert canonical(hidden[seat]) == canonical(actual[0])
    result = {"输入": digest(req), "工作额度": work, "重放候选数": len(keys), "键集": digest(sorted(keys))}
    if swapped:
        result["双射重放"] = ["ABC", swapped]
    return result


def kickoff(c, draw="ABC"):
    leader = dict(pick=dict(group=list(SEATS), arg=dict(leader=dict(i=0))))
    vote = dict(pick=dict(group=list(SEATS), arg=dict(vote=dict(giveUp=False))))
    path = [leader, "auto"]
    if c["m"] == "LL":
        path.append(dict(draw=dict(order=draw)))
    return path + [vote if c.get("d") else "auto", "auto"]


def exercise_errors(new, oracle, fs, ll, cross):
    opening = read_views(oracle, fs, kickoff(fs))
    req = request(opening, "0")
    h = request(opening, "joint")
    bad = ["{", {}, more(), dict(req, work=0), dict(req, work=True), dict(req, work=-1),
           dict(req, audience="J"), dict(req, audience="joint", authorized=True),
           dict(req, views=opening), dict(req, config=fs), dict(req, labels=[]), dict(req, steps=4),
           dict(h, authorized=False), {k: v for k, v in h.items() if k != "authorized"}]
    bad.extend([dict(h, views=list(reversed(h["views"]))),dict(h, views=opening),
                dict(h, views=[dict(v,seat="1") for v in h["views"]])])
    for field in ("secret", "unknown", "kind", "panel", "hand"):
        t = deepcopy(req)
        v = t["views"][0]
        if field == "secret":
            v["initial"]["secret"] = fs
        elif field == "unknown":
            v["log"] = []
        elif field == "kind":
            v["messages"].append(["身份变化", ["医生", "主谋"]])
        elif field == "panel":
            assert v["messages"][0][1].pop() == ";"
        else:
            assert v["messages"][-1][0] == "手牌"
            v["messages"][-1][1].pop()
        bad.append(t)
    with new() as send:
        for invalid in bad:
            expect(send(invalid), "invalid")
        expect(send(req), "partial", 1)
        edited = deepcopy(opening)
        edited[0]["messages"][0][1][2] = "1"
        wrong = [more(0), more(2), dict(more(), config=fs), request(opening, "1", version=1),
                 request(edited, "0", version=1), request(opening, "0", version=2)]
        for invalid in wrong:
            expect(send(invalid), "invalid")
        expect(send(more()), "partial", 1)
        before = read_views(oracle, fs, kickoff(fs)[:-1])
        give_up = dict(pick=dict(group=list(SEATS), arg=dict(vote=dict(giveUp=True))))
        skipped = read_views(oracle, fs, kickoff(fs)[:2] + [give_up, "auto"])
        end = cross["labels"][:76] + [give_up]
        answer = dict(pick=dict(group=list(SEATS), arg=dict(answer=dict(role="平民", key=["医生", "单"]))))
        answered = read_views(oracle, cross["config"], end + ["auto", answer])
        assert answered[0]["messages"][-1][0] == "作答"
        for outside in (before, skipped, answered):
            expect(send(request(outside, "0")), "outOfScope")
        expect(send(more()), "partial", 1)
    letters = [read_views(oracle, ll, kickoff(ll, draw)) for draw in ("ABC", "BAC")]
    conflict = [letters[0][0], letters[1][1], letters[0][2]]
    with new() as send:
        failure = expect(send(request(conflict, "joint")), "contradiction", 1)
        reason = next((v for v in failure.values() if isinstance(v, str) and "双射" in v), None)
        assert reason, failure
    for i in (1, 2):
        mismatched = deepcopy(opening)
        mismatched[i]["initial"]["loops"] += 1
        with new() as send:
            expect(send(request(mismatched, "joint")), "contradiction", 1)
            expect(send(request(opening, "joint", version=1)), "invalid", 1)
            expect(send(more()), "contradiction", 1)
            expect(send(request(opening, "joint")), "partial", 2)
            expect(send(more(1)), "invalid", 2)
    return {"拒绝格式与越权": len(bad), "拒绝版本与篡改": len(wrong), "越界": 3,
            "拒绝后原版本继续": True, "联合矛盾": reason, "禁止覆盖他席冲突初见": [1, 2]}


def verify(native, forward, *, cwd=None, env=None):
    assert __debug__
    configs = {c["m"]: c for c in json.loads((LEAN / "tests/configs.json").read_bytes())}
    assert set(configs) == {"FS", "BTX", "BTX+", "MZ", "MC", "HSA", "WM", "AHR", "LL"}
    same = json.loads((FIXTURES / "same.json").read_bytes())
    cross = json.loads((FIXTURES / "cross.json").read_bytes())

    def new():
        return client(native, cwd, env)

    results = {}
    with client(forward, cwd, env, oracle=True) as oracle:
        results["拒绝与恢复"] = exercise_errors(new, oracle, configs["FS"], configs["LL"], cross)
        print("权限、范围、版本、原会话保持及 LL 矛盾核对通过", flush=True)
        for m, c in configs.items():
            labels = kickoff(c)
            views = read_views(oracle, c, labels)
            assert all(v["messages"][-1][0] == "手牌" for v in views)
            for a in AUDIENCES:
                with new() as send:
                    result = collect(send, oracle, request(views, a), labels)
                    results[m + "/" + a] = result
                    print(m, a, result["工作额度"], result["重放候选数"], flush=True)
        views, labels = same["views"], same["labels"]
        with new() as send:
            results["第二天首次提交"] = collect(send, oracle, request(views, "joint"), labels)
        with new() as send:
            # 第 14 边 0 号从 9 条跳到 11 条。10 条不对应合法原始停点。
            partial = send(request(prefix(views, 10), "0"))
            assert partial["status"] in ("partial", "contradiction") and not partial["results"]
            results["原子发布中点"] = partial["status"]
            results["补全发布"] = collect(send, oracle, request(prefix(views, 11), "0", version=1), labels[:14])
            expect(send(more(1)), "invalid")
            expect(send(more(2)), "partial", 2)
        with new() as send:
            start = read_views(oracle, same["config"], labels[:4])
            results["追加前"] = collect(send, oracle, request(start, "joint"), labels[:4])
            expect(send(dict(request(views, "joint", version=1), authorized=False)), "invalid")
            results["追加至第二天"] = collect(send, oracle, request(views, "joint", version=1), labels)
        print("第二天首次提交、原子发布截点和追加验证通过", flush=True)
    return results


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("测试必须开启断言")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--native", type=Path, default=LEAN / ".lake/build/bin/protagonist.exe")
    parser.add_argument("--forward", type=Path, default=LEAN / ".lake/build/bin/forward.exe")
    options = parser.parse_args()
    print("协议复验通过", len(verify(options.native.resolve(), options.forward.resolve())))
