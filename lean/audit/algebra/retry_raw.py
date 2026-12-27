"""G7 原始拒绝前缀的进程外复现。只发协议消息，不依赖旧规则库。"""

import argparse
import hashlib
import json
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
H = ["0", "1", "2"]
SEATS = H + ["J"]


def pick(group, kind, **kw):
    return {"pick": {"group": group, "arg": {kind: kw}}}


def choice(user, name, *args):
    return pick([user], "choice", name=name, args=list(args))


def labels(scholar, ordinary):
    """前缀的自动边数与控制人显式固定。"""
    yield pick(H, "leader", i=0), 1
    yield pick(H, "vote", giveUp=False), 1 if scholar else 5
    if scholar:
        yield choice("J", "轮初强制", "友"), 3
    yield choice("J", "结束"), 3
    yield pick(["J"], "play", cards=[["不安+1", 1], ["密谋+2", 1], ["横向移动", 1]],
               targets=["男学生", "医院", "神社"]), 0
    yield pick(["0"], "play", cards=[["友好+2", 1]], targets=["女学生"]), 0
    yield pick(["1"], "play", cards=[["友好+2" if scholar else "友好+1", 1]],
               targets=["学者" if scholar else "神社"]), 0
    yield pick(["2"], "play", cards=[["友好+1", 1]], targets=["都市"]), 4
    yield choice("J", "禁密", "刑警" if ordinary else "女学生", "放弃", ";"), 11
    yield choice("J", "结束"), 4


ASK = choice("0", "友好", "女学生", "1", "学校", "", "男学生")
NO = choice("J", "拒绝")
DOWN = choice("0", "友好", "学者", "1", "医院", "-1")
UP = choice("0", "友好", "学者", "1", "医院", "1")


def scenario(call, *, loops=1, scholar=False, ordinary=False):
    cfgs = json.loads((ROOT / "tests/configs.json").read_text(encoding="utf8"))
    cfg = next(c for c in cfgs if c["m"] == "WM")
    cfg["loops"] = loops
    if ordinary:
        cast = {a["name"]: a for a in cfg["roster"]}
        cast["女学生"]["role"], cast["刑警"]["role"] = cast["刑警"]["role"], cast["女学生"]["role"]
    if scholar:
        cfg["roster"].append(dict(name="学者", role=dict(front="平民", back=None),
                                  origin="医院", sources=[]))
    assert call("validate", config=cfg)
    start = call("initialize", config=cfg)["id"]
    base = [v for action, n in labels(scholar, ordinary) for v in [action] + ["auto"] * n]
    cycle = [ASK, NO if ordinary else "auto", "auto"]
    sequence = base + cycle * 32
    ids = [start]
    for x in sequence:
        result = call("step", id=ids[-1], label=x)
        ids.append(result["id"])
        assert result["entry"]["label"] == x
    expanded = call("expand", id=start, labels=[l for l in sequence if l != "auto"])
    assert expanded["labels"] == sequence
    replay = call("replay", id=start, labels=sequence)["id"]
    state = call("state", id=ids[-1])
    assert call("state", id=replay) == state == call("state", id=expanded["result"]["id"])
    suffix = {seat: [] for seat in SEATS}
    for n in range(33):
        pos = len(base) + len(cycle) * n
        s = state["log"][pos - 1]["after"]
        assert (s["loop"], s["day"], s["phase"], s["board"]["meter"]) == (1, 1, "6", n)
        assert call("domain", id=ids[pos])["labels"] == (
            [choice("0", "结束"), ASK] + ([DOWN, UP] if scholar else []))
        assert all([a, "学校"] in s["board"]["loc"] for a in ("女学生", "男学生"))
        assert [["女学生", "友"], 2] in s["board"]["tokens"]
        assert [["男学生", "不安"], 1] in s["board"]["tokens"]
        if not n:
            continue
        for seat in SEATS:
            suffix[seat].append(["友好声明", ["女学生", "1", "男学生"]])
            if seat == "0":
                suffix[seat].append(["参数", ["男学生"]])
            suffix[seat].append(["盘面", ["槽", "=", str(n), ";"]])
            if ordinary and seat == "J":
                suffix[seat].append(["选择", ["拒绝"]])
            suffix[seat].append(["拒绝", ["女学生"]])
    records = [r for _, r in state["now"]["records"]]
    assert sum(r["name"] == "拒绝" for r in records) == 32
    assert not any(r["name"] in {"友好完成", "完成"} for r in records)
    assert [r["args"] for r in records if r["name"] == "槽上升"] == [
        [str(i), str(i + 1)] for i in range(32)]
    observations = {}
    for seat in SEATS:
        before = call("observe", id=ids[len(base)], seat=seat)
        assert call("observe", id=ids[-1], seat=seat, length=len(base)) == before
        observed = call("observe", id=ids[-1], seat=seat)
        assert observed["messages"] == before["messages"] + suffix[seat]
        assert observed == call("observe", id=replay, seat=seat)
        observations[seat] = observed
    if scholar:
        for n, action, final in [(29, UP, 30), (30, DOWN, 29), (31, DOWN, 30)]:
            prev = ids[len(base) + len(cycle) * n]
            alt = call("expand", id=prev, labels=[action])
            assert alt["labels"] == [action] + ["auto"] * 13
            new = alt["result"]["id"]
            after = alt["result"]["entry"]["after"]
            assert after["board"]["meter"] == final
            assert call("domain", id=new)["labels"] == [choice("0", "结束"), ASK]
            assert sum(r["name"] == "完成" for _, r in after["records"]) == 1
            assert call("state", id=new) == call("state", id=call(
                "replay", id=prev, labels=alt["labels"])["id"])
            for seat in SEATS:
                assert call("observe", id=new, seat=seat)["messages"][-1] == [
                    "盘面", ["槽", "=", str(final), ";"]]
    print(f"WM / {loops}轮1日 / {len(cfg['roster'])}角色 / {'普通' if ordinary else '必定'}拒绝 "
          f"前缀 {len(base)} + {len(cycle)}×32 = {len(sequence)} 步，四席投影与截回一致")
    return observations


def main():
    p = argparse.ArgumentParser()
    p.add_argument("exe", nargs="?", type=Path, default=ROOT / ".lake/build/bin/forward.exe")
    exe = p.parse_args().exe.resolve()
    with exe.open("rb") as f:
        print("SHA256", hashlib.file_digest(f, "sha256").hexdigest())
    with subprocess.Popen([exe], cwd=exe.parent, encoding="utf8",
                          stdin=subprocess.PIPE, stdout=subprocess.PIPE) as proc:
        def call(op, **args):
            proc.stdin.write(json.dumps(dict(op=op, **args), ensure_ascii=False) + "\n")
            proc.stdin.flush()
            reply = json.loads(proc.stdout.readline())
            assert "ok" in reply, (op, reply)
            return reply["ok"]
        try:
            scenario(call, loops=2)
            must = scenario(call)
            may = scenario(call, ordinary=True)
            assert all(may[seat] == must[seat] for seat in H)
            assert may["J"] != must["J"]
            scenario(call, scholar=True)
            print("同一主人公观察与原域，拒绝原因不同。学者 29→30、30→29、31→30 均符合原始语义")
        finally:
            proc.stdin.close()


if __name__ == "__main__":
    main()
