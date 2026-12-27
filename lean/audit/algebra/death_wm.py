"""只通过标准 JSON 接口重演 death-wm.md。未导入项目规则实现。"""
import argparse
import hashlib
import json
import subprocess
from pathlib import Path

from retry_raw import ROOT, H, SEATS, ASK, labels, choice, pick


def check(call, d):
    cfgs = json.loads((ROOT / "tests/configs.json").read_text(encoding="utf8"))
    cfg = next(c for c in cfgs if c["m"] == "WM")
    cfg.update(x=["WM.R6", "WM.R9"], d=d)
    roster = {a["name"]: a for a in cfg["roster"]}
    roster["职员"]["role"]["front"] = "杀人狂"
    roster["巫女"]["role"]["front"] = "时间旅者"
    assert call("validate", config=cfg)
    start = call("initialize", config=cfg)["id"]
    play = [v for v, _ in labels(False, False) if d or "vote" not in v["pick"]["arg"]]
    play += [ASK] * 3 + [choice("0", "结束")]
    menu = call("expand", id=start, labels=play)
    pos = menu["result"]["id"]
    state = menu["result"]["entry"]["after"]
    # 统一行另有兼容盘面投影，按真实字段区分，并交叉核对两种视图。
    flat = "meter" in state
    def board(x):
        if flat and "board" in x:
            assert all(x[k] == x["board"][k] for k in ["meter", "dead", "tokens", "loc"])
        return x if flat else x["board"]
    assert state["phase"] == "9" and state["leader"] == ("1" if flat else 1)
    assert board(state)["meter"] == 4 and board(state)["dead"] == ["刑警"]
    assert state["demands"] == []
    assert call("domain", id=pos)["labels"] == [
        choice("J", "结束"), choice("J", "能力", "巫女", "失败", "神社")]
    play += [choice("J", "结束")]
    reward = call("expand", id=pos, labels=play[-1:])
    closed = reward["result"]["entry"]["after"]
    assert closed["phase"] == "轮末" and closed["demands"] == ["主人公死亡"]
    assert board(closed)["meter"] == 4
    play += [pick(H, "choice", name="放弃", args=[])]
    if d:
        play += [pick(H, "answer", key=["医生", "单"], role="平民")]
    expanded = call("expand", id=start, labels=play)
    trail = expanded["labels"]
    assert [l for l in trail if l != "auto"] == play
    assert trail[:len(menu["labels"])] == menu["labels"]
    final = expanded["result"]["id"]
    manual = start
    trace = []
    for item in trail:
        result = call("step", id=manual, label=item)
        manual = result["id"]
        trace.append(result["entry"])
    replay = call("replay", id=start, labels=trail)["id"]
    end = call("state", id=final)
    assert end["log"] == trace
    assert call("state", id=manual) == end == call("state", id=replay)
    assert call("outcome", id=final) == ["J"] and call("domain", id=final)["labels"] == []
    assert board(end["now"])["meter"] == (0 if d else 4)
    assert {e["after"]["loop"] for e in trace} == {1}
    roles = [e["after"]["phase"] for e in trace]
    assert ("决战准备" in roles) == bool(d)
    assert board(trace[roles.index("9")]["after"])["meter"] == 3
    assert board(trace[roles.index("9")]["after"])["dead"] == []
    values = [board(e["after"])["meter"] for e in trace]
    assert [(a,b) for a,b in zip(values, values[1:]) if b > a] == [
        (0,1), (1,2), (2,3), (3,4)]
    if flat:
        assert state["raises"] and all(e["after"]["friendUses"] == [] for e in trace)
        assert all(e["after"]["raises"] for e in trace if board(e["after"])["meter"] > 0)
    else:
        records = [r for _, r in end["now"]["records"]]
        assert [r["args"] for r in records if r["name"] == "槽上升"] == [
            ["0", "1"], ["1", "2"], ["2", "3"], ["3", "4"]]
        assert not any(r["name"] == "完成" and r["args"][1] == "女学生" for r in records)
    for seat in SEATS:
        obs = call("observe", id=final, seat=seat)
        assert obs == call("observe", id=manual, seat=seat) == call("observe", id=replay, seat=seat)
        events = [(i, m["kind"], m["args"]) for i, e in enumerate(trace)
                  for m in e["messages"] if seat in m["audience"]]
        assert obs["messages"] == [[k, args] for _, k, args in events]
        def selected(key):
            return [(i, x) for i, k, x in events if k == key]
        assert [x for _, x in selected("友好声明")] == [["女学生", "1", "男学生"]] * 3
        assert [x for _, x in selected("参数")] == ([["男学生"]] * 3 if seat == "0" else [])
        assert [x for _, x in selected("拒绝")] == [["女学生"]] * 3
        assert [x for _, x in selected("事件")] == [["医院事故", "未发生"]]
        assert [x for _, x in selected("揭示")] == [["刑警", "深潜者"]]
        assert [x for _, x in selected("主人公死亡")] == [[]] and not selected("失败")
        assert [x for _, x in selected("幕后效果")] == (
            [["职员/杀人狂/死亡"], ["刑警/深潜者/槽"]] if seat == "J" else [])
        assert any(x == ["放弃"] for _, x in selected("选择")) == (seat in H)
        death, = [i for i, x in selected("盘面") if x == ["角色", "刑警", "=", "都市", "死", ";"]]
        rise, = [i for i, x in selected("盘面") if x == ["槽", "=", "4", ";"]]
        reveal = selected("揭示")[0][0]
        loss = selected("主人公死亡")[0][0]
        assert death < rise == reveal < len(menu["labels"]) <= loss < roles.index("轮末")
        assert selected("终局") == [(len(trail) - 1, ["J"])]
    print(f"WM d={d} 共 {len(trail)} 步，日末入口 {roles.index('9')}，刑警死 {death}，"
          f"EX 3→4 及揭示 {rise}，J 结束 {len(menu['labels'])}，发狂 {loss}，轮末 {roles.index('轮末')}，J 胜")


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
            for d in [0, 1]:
                check(call, d)
        finally:
            proc.stdin.close()


if __name__ == "__main__":
    main()
