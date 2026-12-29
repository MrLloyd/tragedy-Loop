"""离线整局验收。制作、全日志及抽取只在本进程内核对。"""
import hashlib
import json
import subprocess
from pathlib import Path

HERE = Path(__file__).resolve().parent
LEAN = HERE.parents[2] / "lean"
EXE = LEAN / ".lake/build/bin/forward.exe"
AUDIT = LEAN / "audit/algebra"
H = list("012")
ALL = ["J", *H]
FIVE = {"女学生", "小女孩", "男学生", "医生", "军人"}


def baseline():
    record = json.loads((AUDIT / "official-931c8fd1c8.json").read_bytes())
    manifest = (AUDIT / "release.json").read_bytes()
    assert hashlib.sha256(manifest).hexdigest() == record["manifest"]
    with EXE.open("rb") as binary:
        digest = hashlib.file_digest(binary, "sha256").hexdigest()
    assert digest == json.loads(manifest)["程序"]["forward"] == record["programs"]["forward"]


def observations(query, config, log):
    views = {s: query("observe", seat=s, length=0) for s in ALL}
    groups = {s: [] for s in H}
    for seat, view in views.items():
        initial = view["initial"]
        assert view["messages"] == []
        assert initial["talk"] == 0 and initial["loops"] == 2
        if seat == "J":
            for key in ("roster", "calendar", "y", "x"):
                assert initial["secret"][key] == config[key]
        else:
            assert initial["secret"] is None and initial == views["0"]["initial"]

    def check(length):
        for seat in ALL:
            assert query("observe", length=length, seat=seat) == views[seat], (length, seat)

    pending = []
    for index, edge in enumerate(log):
        pick = edge["label"].get("pick") if isinstance(edge["label"], dict) else None
        check(index)
        counts = dict.fromkeys(H, 0)
        for msg in edge["messages"]:
            kind, args, audience = msg["kind"], msg["args"], msg["audience"]
            if kind == "盘面" and pending and "放置" in args and "背" not in args:
                assert len(pending) == 6
                for row in pending:
                    assert any(args[k:k+6] == row for k in range(len(args))), (index, row)
                pending.clear()
            if kind in ("选择", "暗置", "参数"):
                assert audience == pick["group"], (index, msg)
                if kind == "暗置":
                    play = pick["arg"]["play"]
                    assert args == [value for (card, num), target in zip(play["cards"], play["targets"])
                                    for value in (card, str(num), target)]
                    for (card, _), target in zip(play["cards"], play["targets"]):
                        pending.append(["放置", audience[0], target, "=", card, ";"])
                    board = next(m["args"] for m in edge["messages"] if m["kind"] == "盘面")
                    assert board.count("背") == len(play["cards"])
                    assert all(card not in board for card, _ in play["cards"])
            elif kind == "手牌":
                assert len(audience) == 1
            elif kind == "字母":
                assert audience == [str("BCA".index(args[0]))]
            elif kind == "轮末失败依据":
                assert audience == ["J"]
            else:
                assert audience == ALL, (index, msg)
            for seat in audience:
                views[seat]["messages"].append([kind, args])
                if kind == "选择" and seat in H:
                    counts[seat] += 1
        for seat in H:
            if counts[seat]:
                groups[seat].append([counts[seat]])
    assert not pending
    check(len(log))
    for seat in H:
        grouped = query("observeGrouped", audience=seat)
        assert grouped["views"] == [views[seat]] and grouped["choiceGroups"] == groups[seat]


def boundaries(name, config, log, winners):
    states = [edge["after"] for edge in log]
    messages = [m for edge in log for m in edge["messages"]]

    def values(kind):
        return [m["args"] for m in messages if m["kind"] == kind]

    assert values("终局") == [winners] and states[-1]["pc"] == {"winner": winners}
    assert all(s["phase"] != "终局" for s in states[:-1])
    assert values("失败") == [[]]
    assert values("轮末失败依据") == [[config["y"]]]
    routes = [s for s in states if s["pc"] == "分流"]
    assert "失败" in routes[0]["demands"] and routes[0]["loop"] == 1
    assert [s["loop"] for s in states if s["phase"] == "商议" and s["pc"] == "商议"] == (
        [1] if name == "庚" else [1, 2])
    if name != "庚":
        reset, = [s for s in states if s["loop"] == 2 and s["pc"] == "轮初强制"]
        assert not reset["tokens"] and not reset["demands"] and not reset["raises"]
    if name != "壬":
        n = 4 if name == "庚" else 3
        assert config["d"] == 0 and config["y"] == "WM.R5"
        assert values("友好声明") == [["小女孩", "1"]] * n
        assert values("拒绝") == [["小女孩"]] * n
        assert [s["meter"] for j, s in enumerate(states) if j and
                s["meter"] != states[j-1]["meter"]] == list(range(1, n+1))
        assert routes[0]["raises"] and routes[0]["meter"] == n
        if n == 4:
            assert values("主人公死亡") == [[]] and all(s["loop"] == 1 for s in states)
            assert len(routes) == 1
        else:
            assert not values("主人公死亡") and reset["meter"] == 3
            assert len(routes) == 2 and not routes[1]["raises"] and "失败" not in routes[1]["demands"]
        return
    assert "d" not in config and config["y"] == "LL.R3" and "LL.R11" in config["x"]
    assert len(routes) == 1 and [["神社", "密"], 2] in routes[0]["tokens"]
    assert values("字母") == [["B"], ["C"], ["A"]]
    assert not values("拒绝") and not values("揭示")
    before, lock, end = states[-3:]
    for state in (routes[0], reset, before):
        assert set(state["沟通"]) == FIVE and state["lock"] is None
    assert values("友好声明")[-1] == ["职员", "1"]
    assert all(not s["winners"] and s["lock"] is None for s in states[:-2])
    assert before["tokens"] == [[["职员", "友"], 3]]
    assert log[-2]["label"]["pick"] == dict(group=["J"], arg={"choice": {"name": "接受", "args": []}})
    assert lock["phase"] == "6" and lock["loop"] == lock["day"] == 2
    assert lock["letters"] == list("BCA") and lock["lock"] == ["0"]
    assert set(lock["沟通"]) == FIVE | {"职员"} and len(lock["沟通"]) == 6
    assert lock["friendUses"] == before["friendUses"] + [[[2, [2, "6"]], ["0", ["职员", 1]]]]
    assert not lock["revealed"] and not end["revealed"] and log[-1]["label"] == "auto"


def run(name, winners):
    start, replay = map(json.loads, (HERE / f"{name}.jsonl").read_bytes().splitlines())
    assert start["op"] == "initialize" and replay["op"] == "replay" and replay["id"] == 0
    with subprocess.Popen([EXE], stdin=subprocess.PIPE, stdout=subprocess.PIPE, encoding="utf8") as proc:
        def send(request):
            print(json.dumps(request, ensure_ascii=False), file=proc.stdin, flush=True)
            result = json.loads(proc.stdout.readline())
            assert "ok" in result, (name, request["op"], result)
            return result["ok"]

        assert send(start)["id"] == 0
        handle = send(replay)["id"]

        def query(op, **params):
            return send(dict(op=op, id=handle, **params))

        assert query("outcome") == winners
        for op in ("enabled", "effective", "domain"):
            assert query(op) == dict(mode="终局", group=[], discussion=[], labels=[])
        assert query("successors", offset=0, size=1) == []
        log = query("state")["log"]
        assert [entry["label"] for entry in log] == replay["labels"]
        boundaries(name, start["config"], log, winners)
        observations(query, start["config"], log)
    assert proc.returncode == 0
    print(f"{name} {len(log)} 步，胜者 {'、'.join(winners)}，逐席与终局检查通过")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("请关闭 Python 优化模式以启用断言")
    baseline()
    run("庚", ["J"])
    run("辛", H)
    run("壬", ["0"])

