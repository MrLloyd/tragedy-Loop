"""全历史入口和独立窗口回归。正式求解从不接收重放标签。"""
from copy import deepcopy
import json
import sys
import unittest
from subprocess import PIPE, Popen

from fixtures import cases
from common import LEAN, BIN, ORIGINAL, session, load, view, compare, keys

sys.path.insert(0, str(LEAN / "Inverse"))
import incremental_test


def texts(*cs):
    return [json.dumps(c, ensure_ascii=False) for c in cs]


class ExistingSessionCases(incremental_test.IncrementalTest):
    """沿用原始会话的所有断言，在独立程序上执行。"""
    def setUp(self):
        def launch(exe):
            return self.enterContext(Popen([exe], stdin=PIPE, stdout=PIPE, encoding="utf-8"))
        self.forward = launch(ORIGINAL / "forward.exe")
        self.solver = launch(BIN / "historyRules.exe")
        self.fs, labels = incremental_test.fixture("FS")
        self.fs["d"] = 0
        self.opening = labels[:1] + ["auto"] * 3


def stage_checks(f, solve, old, all_cases):
    for case in all_cases[:18:2]:
        c = case["config"]
        a = "team" if c["m"] == "LL" else "0"
        alt = dict(c, title="同一公开历史😀\0;" + c["m"])
        bad = dict(c, days=0)
        args = dict(starts=texts(c, alt, c, bad), audience=a)
        for i in (0, 2, 5):
            h = view(f, case, a, i)
            ref = old("solve", history=h, stage=i, **args)
            opt = solve("solve", history=h, stage=i, **args)
            assert len(keys(ref)) == 2 and keys(ref) == keys(opt)
            assert opt["stats"]["sharedHit"] == 2, (c["m"], opt["stats"])
            assert sorted(x["title"] for x in opt["configs"]) == sorted((c["title"], alt["title"]))
            if i == 2:
                for key, config in zip(opt["keys"], opt["configs"], strict=True):
                    one = old("solve", history=h, stage=i, audience=a, starts=texts(config))
                    assert keys(one) == {key}, (c["m"], key, config["title"])
            assert len(keys(solve("solve", audience=a, history=h, stage=i))) == 0
        before = view(f, case, a, 2)
        later = view(f, case, a, 5)
        result = solve("begin", history=before, stage=1, **args)
        assert not keys(result) and result["stats"]["sharedMiss"] == 2
        assert "error" in solve("advance", history=before, stage=0, audience=a)
        assert "error" in solve("solve", history=before, stage=1, audience="J")
        assert "error" in solve("advance", history=before, stage=2, audience=a, starts=[])
        assert len(keys(solve("advance", history=before, stage=2, audience=a))) == 2
        assert len(keys(solve("advance", history=later, stage=5, audience=a))) == 2
        assert "error" in solve("advance", history=before, stage=5, audience=a)
        assert len(keys(solve("advance", history=later, stage=5, audience=a))) == 2
    print("九配置小阶段与原始 stage、同键、不同键、未命中后续算、会话错误隔离通过", flush=True)


def windows(f, bench, all_cases):
    by_name = {c["name"]: c for c in all_cases}
    for c in all_cases:
        h = view(f, c)
        load(bench, [c])
        compare(bench, h, 1)
        # 同一末条，插入一条重复的早期消息。有限窗口不能解释这一整串。
        bad = deepcopy(h)
        bad["messages"].insert(0, bad["messages"][0])
        compare(bench, bad, 0)
        # 余额不够的同一窗口必须排除该次命中。
        load(bench, [dict(c, budget=len(c["labels"]) - c["cut"] - 1)])
        compare(bench, h, 0)
    print(len(all_cases), "个原始后续窗口的肯定、早期矛盾及额度不足回归通过", flush=True)

    for audience in ("0", "1", "2", "team"):
        abc, acb = (by_name[name] for name in ("LL-power", "LL-draw"))
        load(bench, [acb], audience)
        compare(bench, view(f, abc, audience), int(audience == "0"))
        load(bench, [abc, acb], audience)
        compare(bench, view(f, abc, audience), 1)

    # 按同一次发放查三席。第 0、1 席同时收到 A，不存在相容双射。
    from itertools import permutations
    abc = by_name["LL-power"]
    full = view(f, abc, "team", 3)
    bad = deepcopy(full)
    letter = next(m for m in bad[1]["messages"] if m[0] == "字母")
    assert letter[1] == ["B"]
    letter[1] = ["A"]
    paths = []
    for order in permutations("ABC"):
        item = deepcopy(abc)
        item["labels"][2]["draw"]["order"] = "".join(order)
        item.update(cut=3, budget=0)
        paths.append(item)
    for seat in (0, 1):
        load(bench, paths, str(seat))
        compare(bench, bad[seat], 1)
    load(bench, paths, "team")
    compare(bench, full, 1)
    compare(bench, bad, 0)
    print("LL 六种双射与联合矛盾通过", flush=True)

    for name, cut in (("LL-third", 51), ("FS-virtual", 57), ("FS-reveal", 56)):
        item = by_name[name]
        assert item["labels"][cut]["pick"]["arg"]["choice"]["name"] == "结束"
        target = view(f, item, length=cut + 2)
        load(bench, [dict(item, cut=cut, budget=2)])
        compare(bench, target, 1)
        bad = deepcopy(target)
        bad["messages"].append(target["messages"][-1])
        compare(bench, bad, 0)
        load(bench, [dict(item, cut=cut, budget=1)])
        compare(bench, target, 0)
    print("九任意两步、提前截点及跨日或轮末回归通过", flush=True)

    follow = by_name["FS-follow"]
    rumor = by_name["FS-rumor"]
    # 同一剧本，同样的公开历史。先用流言者不再有流言可用。
    wrong = deepcopy(follow)
    wrong["labels"][rumor["cut"]] = rumor["labels"][rumor["cut"]]
    target = view(f, follow)
    assert view(f, wrong, length=wrong["cut"]) == view(f, follow, length=follow["cut"])
    load(bench, [wrong])
    denied = compare(bench, target, 0)
    assert denied["excluded"] > 0
    for pair in ([follow, wrong], [wrong, follow]):
        load(bench, pair)
        stats = compare(bench, target, 1)
        assert not stats["sharedHit"] and not stats["sharedMiss"]

    # 不同隐藏日历使整段比较不命中，但已证明当前字段足够的子式仍可相同。
    for name in ("FS-card", "FS-friend"):
        src = deepcopy(by_name[name])
        if name == "FS-card":
            src["cut"] -= 1
        other = deepcopy(src)
        other["config"]["calendar"][0]["secret"] += "未公开"
        load(bench, [src, other])
        stats = compare(bench, view(f, src), 2)
        assert stats["expressions"] >= 2 and not stats["sharedHit"], stats

    # 交换亲友与主谋的身份。牌效读取完整身份表，共享只能发生在相容子式。
    x = deepcopy(by_name["FS-card"])
    x["cut"] -= 1
    y = deepcopy(x)
    doctor, clerk = (next(r for r in y["config"]["roster"] if r["name"] == name)
                     for name in ("医生", "职员"))
    doctor["role"], clerk["role"] = clerk["role"], doctor["role"]
    load(bench, [x, y])
    stats = compare(bench, view(f, x), 2)
    # 一次主写与两次公开差分，共享只代换这些表达式。
    assert stats["expressions"] == 3 and not stats["sharedHit"], stats

    plus = deepcopy(y)
    plus["labels"][12]["pick"]["arg"]["play"]["cards"][0][0] = "密谋+2"
    assert view(f, plus)["messages"][-1][1][-2] == "2"
    for pair in ([x, plus], [plus, x]):
        load(bench, pair)
        for item in pair:
            compare(bench, view(f, item), 1)
    print("LL 各视角、FS 限次同盘分支及跨隐藏日历/身份的子式复用通过", flush=True)


def deep(f, bench, solve, all_cases):
    for case in all_cases[:18]:
        h = view(f, case)
        # 先独立证实优先路径可跑通，再从根实际调用。没有把此路径发给求解入口。
        load(bench, [dict(case, cut=0)])
        assert bench("probe", history=h) == [True], case["name"]
        c = case["config"]
        args = dict(audience="0", history=h, stage=len(case["labels"]))
        result = solve("begin", starts=texts(c, dict(c, title=c["title"] + "·甲")), **args)
        assert len(keys(result)) == 2 and result["stats"]["guided"] == 1
        assert result["stats"]["sharedHit"] == 1
        # 额度增加，仍允许在完整目标的早期截点停下。
        args["stage"] += 1
        assert keys(solve("advance", **args)) == keys(result)
    print("九配置从根到行动增加与第五阶段的 18 组实际入口、增加预算复查通过", flush=True)


if __name__ == "__main__":
    paths = cases()
    with session("forward") as f, session("historyBench") as bench, \
            session("historyRules") as solve, session("solver") as old:
        stage_checks(f, solve, old, paths)
        windows(f, bench, paths)
        deep(f, bench, solve, paths)
    unittest.main(verbosity=2)
