"""用正式正向前缀逐次核对增量调用与原始 solve。运行 python -B Inverse/incremental_test.py -v。"""
import json
import unittest
from copy import deepcopy
from pathlib import Path
from subprocess import PIPE, Popen

from regression import ask


ROOT = Path(__file__).resolve().parents[1]


def fixture(name):
    lines = (ROOT / "tests" / f"{name}.jsonl").read_text("utf8").splitlines()
    return json.loads(lines[0])["config"], json.loads(lines[1])["labels"]


class IncrementalTest(unittest.TestCase):
    def setUp(self):
        def launch(name):
            return self.enterContext(Popen([ROOT / ".lake/build/bin" / f"{name}.exe"],
                                           stdin=PIPE, stdout=PIPE, encoding="utf8"))

        self.forward = launch("forward")
        self.solver = launch("solver")
        self.fs, labels = fixture("FS")
        self.fs["d"] = 0  # 不走决战复原
        self.opening = labels[:1] + ["auto"] * 3

    def view(self, config, labels, audience="0"):
        i = ask(self.forward, op="initialize", config=config)["ok"]["id"]
        j = ask(self.forward, op="replay", id=i, labels=labels)["ok"]["id"]

        def seat(s):
            return ask(self.forward, op="observe", seat=s, id=j)["ok"]

        return [seat(s) for s in "012"] if audience == "team" else seat(audience)

    def compare(self, history, stage, size, configs=None, audience="0"):
        request = dict(audience=audience, history=history, stage=stage)
        if configs is not None:
            self.starts = [json.dumps(c, ensure_ascii=False) for c in configs]
            result = ask(self.solver, op="begin", starts=self.starts, **request)
        else:
            result = ask(self.solver, op="advance", **request)
        expected = ask(self.solver, op="solve", starts=self.starts, **request)
        for result_set in (expected, result):
            self.assertIs(result_set.get("complete"), False, result_set)
            self.assertEqual(len(result_set["configs"]), size)
            self.assertEqual(len(result_set["keys"]), size)
            self.assertEqual(len(set(result_set["keys"])), size)
        self.assertEqual(set(result["keys"]), set(expected["keys"]))
        # 本组样本中重复键只对应完全相同的配置文本。
        self.assertEqual(dict(zip(result["keys"], result["configs"])),
                         dict(zip(expected["keys"], expected["configs"])))
        return result["configs"]

    def test_late_arrivals(self):
        def make(loop=None, day=None):
            c = deepcopy(self.fs)
            for field, value, name, origin in (("loop", loop, "神灵", "神社"),
                                               ("day", day, "转校生", "学校")):
                if value is not None:
                    c["roster"].append(dict(self.fs["roster"][-1], name=name, origin=origin))
                    c["extra"][field] = value
            return c

        candidates = [make(), make(2), make(day=1), make(2, 1)]
        first = self.view(self.fs, self.opening)
        for c in candidates:
            self.assertEqual(self.view(c, self.opening), first)
        early = make(1)
        self.assertNotEqual(self.view(early, self.opening), first)
        found = self.compare(first, 4, 4, candidates + [early])
        self.assertCountEqual(found, candidates)

        # 轮初连续四条自动边静默。阶段 9 进入第一天，阶段 10 才能看到转校生。
        silent = self.opening + ["auto"] * 4
        end = {"pick": {"group": ["J"], "arg": {"choice": {"name": "结束", "args": []}}}}
        self.assertEqual(self.view(candidates[-1], silent), first)
        arrival = self.view(candidates[-1], silent + [end, "auto"])
        self.assertIn("转校生", arrival["messages"][-1][1])
        self.compare(arrival, 9, 0)
        self.assertCountEqual(self.compare(arrival, 10, 2), candidates[2:])

        # 无登场消息的第 10 步与登场前不可区分。直到看到阶段 2 才能排除。
        self.compare(first, 4, 4, candidates)
        absent = self.view(self.fs, silent + [end, "auto"])
        self.assertEqual(absent, self.view(self.fs, silent + [end]))
        self.assertCountEqual(self.compare(absent, 10, 4), candidates)
        phase_two = self.view(self.fs, silent + [end] + ["auto"] * 3)
        self.assertEqual(phase_two["messages"][-1], ["盘面", ["阶段", "=", "2", ";"]])
        self.assertCountEqual(self.compare(phase_two, 12, 2), candidates[:2])

        # 第一轮就有神灵也是合法首盘，越界轮日不能产生证人。
        early_view = self.view(early, self.opening)
        self.assertEqual(self.compare(early_view, 4, 1, candidates + [early]), [early])
        self.compare(first, 4, 0, [make(3), make(day=2)])

    def test_atomic_and_session(self):
        first = self.view(self.fs, self.opening)
        self.assertEqual([m[0] for m in first["messages"][-2:]], ["盘面", "手牌"])
        partial = dict(first, messages=first["messages"][:-1])
        self.compare(partial, 9, 0, [self.fs, self.fs])
        self.compare(first, 9, 1)  # 阶段 9 已有更新消息，命中只存在于已展开记录

        request = dict(op="advance", history=first, audience="0", stage=9)
        changed = deepcopy(first)
        changed["messages"][0][1][2] = "1"
        revised = dict(first, initial=dict(first["initial"], loops=3))
        for invalid in (dict(audience="1"), dict(stage=3), dict(history=partial),
                        dict(history=changed), dict(history=revised), dict(starts=[]),
                        dict(op="begin", audience="J")):
            self.assertIn("error", ask(self.solver, **(request | invalid)))
        self.compare(first, 9, 1)
        self.compare(first, 4, 0, [])  # 显式重开，清除旧根
        self.compare(first, 4, 0)

    def test_budget_and_normalization(self):
        first = self.view(self.fs, self.opening)
        self.compare(first, 3, 0, [self.fs])
        self.compare(first, 4, 1)
        reordered = deepcopy(first)
        hand = reordered["messages"][-1][1]
        hand[:] = hand[2:] + hand[:2]  # 手牌按完整实例成对排序，消息本身不调序
        self.assertNotEqual(first, reordered)
        self.compare(reordered, 4, 1)

    def test_secret_paths(self):
        # 手下四种秘密初区在复原前投影完全一样，复原后分别可见。
        self.fs["roster"][-1].update(name="手下", origin=None)
        before, after = [], []
        for area in ("医院", "神社", "都市", "学校"):
            choose = {"pick": {"group": ["J"], "arg": {"area": {"z": area}}}}
            path = self.opening[:2] + [choose, "auto"]
            before.append(self.view(self.fs, path))
            after.append(self.view(self.fs, path + ["auto"]))
        self.assertEqual(before, [before[0]] * 4)
        self.assertEqual(len({json.dumps(h) for h in after}), 4)
        for target in (after[0], after[-1]):
            self.compare(before[0], 5, 1, [self.fs])
            self.compare(target, 5, 1)

    def test_team(self):
        ll, labels = fixture("LL")
        pre = self.view(ll, labels[:2], "team")
        team = self.view(ll, labels, "team")
        alternate = self.view(ll, labels[:2] + [{"draw": {"order": "BAC"}}], "team")
        conflict = [team[0], alternate[1], team[2]]
        self.assertIn("error", ask(self.solver, op="advance", audience="team", history=pre, stage=3))
        for history, size in ((team, 1), (conflict, 0)):
            self.compare(pre, 3, 1, [ll], "team")
            rewritten = deepcopy(pre)
            rewritten[1]["messages"].pop()
            self.assertIn("error", ask(self.solver, op="advance", audience="team",
                                       history=rewritten, stage=3))
            self.compare(history, 3, size, audience="team")


if __name__ == "__main__":
    unittest.main()
