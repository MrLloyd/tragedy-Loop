"""正向生成独立观察，检查逆向片段。运行目录为 lean。"""
from pathlib import Path
import json
from subprocess import Popen, PIPE
from copy import deepcopy
from contextlib import ExitStack


def ask(proc, **request):
    proc.stdin.write(json.dumps(request, ensure_ascii=False) + "\n")
    proc.stdin.flush()
    line = proc.stdout.readline()
    assert line, proc.poll()
    return json.loads(line)


def run(f, solver):
    def view(c, labels=(), seat="0"):
        i = ask(f, op="initialize", config=c)["ok"]["id"]
        if labels:
            i = ask(f, op="replay", id=i, labels=labels)["ok"]["id"]
        return ask(f, op="observe", seat=seat, id=i)["ok"]

    def check(history, configs, depth=0, audience="0", size=1, op="scan", **kw):
        result = ask(solver, op=op, history=history, audience=audience,
                     depth=depth, configs=configs, **kw)
        assert result.get("complete") is False, result
        assert len(result["configs"]) == len(result["keys"]) == len(set(result["keys"])) == size, result
        return result["keys"]

    configs = json.loads(Path("tests/configs.json").read_text("utf8"))
    assert len(configs) == 9
    for c in configs:
        h = view(c)
        reordered = dict(c, roster=c["roster"][::-1], calendar=c["calendar"][::-1])
        changed = dict(c, title="新标题😀\x00;:" + "字"*100)
        check(h, [c, reordered, changed, dict(c, loops=0)], size=2)
    fs = configs[0]
    h = view(fs)
    explicit = deepcopy(fs)
    next(x for x in explicit["roster"] if x["name"] == "职员")["sources"] = [["FS.R1", 1]]
    keys = check(h, [fs, explicit])
    hermit = deepcopy(fs)
    hermit["roster"][-1].update(name="仙人", origin="医院")
    hermit["extra"]["limit"] = 10**80
    larger = dict(hermit, extra=dict(hermit["extra"], limit=10**80 + 1))
    check(view(hermit), [hermit, larger], size=2)
    idx = ask(solver, op="encode", text=json.dumps(fs, ensure_ascii=False))["index"]
    assert check(h, [], op="cell", index=idx) == keys
    starts = [json.dumps(fs, ensure_ascii=False)] * 2
    for stage in [0, 1]:
        assert check(h, [], op="solve", stage=stage, starts=starts) == keys
    check(h, [], op="solve", stage=1, size=0)
    check(h, [], op="round", round="3", size=0)
    assert "error" in ask(solver, op="scan", audience="J", history=h, configs=[fs], depth=0)
    assert "error" in ask(solver, op="scan", audience="0", history=view(fs, seat="J"), configs=[fs], depth=0)
    # 两条合法作答路径，末状态所有字段完全一致。
    labels = json.loads(Path("tests/FS.jsonl").read_text("utf8").splitlines()[1])["labels"]
    def final(role):
        labels[4]["pick"]["arg"]["answer"]["role"] = role
        i = ask(f, op="initialize", config=fs)["ok"]["id"]
        j = ask(f, op="replay", id=i, labels=labels)["ok"]["id"]
        return (ask(f, op="state", id=j)["ok"]["now"],
                ask(f, op="observe", seat="0", id=j)["ok"]["messages"])
    u, hu = final("平民")
    v, hv = final("主谋")
    assert u == v and hu != hv and hu[-3:] == hv[-3:]
    ll = configs[-1]
    path = json.loads(Path("tests/LL.jsonl").read_text("utf8").splitlines()[1])["labels"]
    def draw(order, seat):
        return view(ll, path[:2]+[{"draw":{"order":order}}], seat)
    a,b,c = [draw("ABC", i) for i in "012"]
    assert a == draw("ACB", "0") and b != draw("ACB", "1")
    check(a, [ll], 3)
    check(a, [], op="solve", stage=3, starts=[json.dumps(ll, ensure_ascii=False)])
    check([a,b,c], [ll], 3, "team")
    also_a = draw("BAC", "1")
    check(also_a, [ll], 3, "1")
    check([a,also_a,c], [ll], 3, "team", 0)
    # 保留末条，改变较早消息的重数。相同尾部不足以匹配。
    duplicate = deepcopy(a)
    duplicate["messages"].insert(0, a["messages"][0])
    check(duplicate, [ll], 3, size=0)
    check(view(ll, path[:1]), [ll], 1)
    check(a, [ll], 2, size=0)
    print("九模组初见、判同、全域格、权限、联合冲突、重复消息及未结束前缀通过")


if __name__ == "__main__":
    with ExitStack() as stack:
        def start(name):
            return stack.enter_context(Popen([f".lake/build/bin/{name}.exe"], stdin=PIPE,
                                             stdout=PIPE, encoding="utf8"))
        run(start("forward"), start("solver"))
