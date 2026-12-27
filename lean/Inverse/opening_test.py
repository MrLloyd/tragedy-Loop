"""只把授权历史交给 opening。运行 python -B -X utf8 Inverse/opening_test.py -v。"""
import json
import unittest
from copy import deepcopy
from subprocess import PIPE, Popen

from incremental_test import ROOT, fixture
from regression import ask


class OpeningTest(unittest.TestCase):
    def setUp(self):
        def launch(name):
            return self.enterContext(Popen([ROOT / ".lake/build/bin" / f"{name}.exe"],
                                           stdin=PIPE, stdout=PIPE, encoding="utf8"))

        self.forward = launch("forward")
        self.solver = launch("solver")
        self.fs, path = fixture("FS")
        self.path = path[:4]
        self.path[2]["pick"]["arg"]["vote"]["giveUp"] = False
        self.fs["calendar"][0]["note"] = "公开说明 ; 含 = 与空格"

    def history(self, config, labels, audience="0"):
        first = ask(self.forward, op="initialize", config=config)["ok"]["id"]
        last = ask(self.forward, op="replay", id=first, labels=labels)["ok"]["id"]

        def view(seat):
            return ask(self.forward, op="observe", id=last, seat=seat)["ok"]

        return [view(s) for s in "012"] if audience == "team" else view(audience)

    def request(self, history, offset=0, limit=1, audience="0"):
        return ask(self.solver, op="opening", audience=audience, history=history,
                   offset=offset, limit=limit)

    def page(self, history, offset=0, limit=1, audience="0"):
        reply = self.request(history, offset, limit, audience)
        self.assertIs(reply.get("complete"), False, reply)
        total = reply["total"]
        self.assertEqual(reply["next"], offset + limit if offset + limit < total else None)
        self.assertEqual(len(reply["keys"]), len(reply["configs"]))
        self.assertEqual(len(set(reply["keys"])), len(reply["keys"]))
        self.assertLessEqual(len(reply["keys"]), limit)
        for template in reply["configs"]:
            self.assertNotIn("title", template)
            for row in template["calendar"]:
                self.assertNotIn("secret", row)
        return reply

    def assert_fs_witnesses(self, history, templates, x=0):
        # 还原为旧格式，以原始层和完整观察独立核对模板的实例。
        configs = deepcopy(templates)
        for c in configs:
            c["title"] = "任意标题"
            for row in c["calendar"]:
                row["secret"] = "另一个秘密说明"
            if c["extra"].get("limit") == "X":
                c["extra"]["limit"] = x
        result = ask(self.solver, op="scan", audience="0", history=history,
                     configs=configs, depth=len(self.path))
        self.assertEqual(len(result["keys"]), len(configs), result)

    def test_fs_blocks(self):
        history = self.history(self.fs, self.path)
        # 四个普通角色且无额外约束，各名单的结构候选全合法。
        # 按身份分配数乘当事人个数，四块长度分别为 720、5500、5500、32580。
        all_keys = set()
        result = []
        for start, length, extras in ((0, 720, {}), (720, 5500, {"day": 1}),
                                      (6220, 5500, {"loop": 2}),
                                      (11720, 32580, {"loop": 2, "day": 1})):
            head = self.page(history, start, 2)
            self.assertEqual(head["total"], 44300)
            self.assertEqual(len(head["configs"]), 2)
            for c in head["configs"]:
                self.assertEqual({k: c["extra"][k] for k in ("day", "loop") if k in c["extra"]},
                                 extras)
                self.assertEqual(len(c["roster"]), 4 + len(extras))
                self.assertEqual(c["calendar"][0]["title"], "自杀")
                self.assertEqual(c["calendar"][0]["note"], self.fs["calendar"][0]["note"])
            edge = self.page(history, start + length - 1, 2)
            self.assertEqual(len(edge["configs"]), 2 if edge["next"] is not None else 1)
            if edge["next"] is not None:
                self.assertEqual(edge["keys"][1:], self.page(history, start + length)["keys"])
            keys = head["keys"] + edge["keys"][:1]
            self.assertTrue(all_keys.isdisjoint(keys))
            all_keys.update(keys)
            result.extend(head["configs"] + edge["configs"][:1])
        self.assertEqual(len(all_keys), 12)
        self.assert_fs_witnesses(history, result)

    def test_private_text_and_public_note(self):
        original = self.history(self.fs, self.path)
        other = deepcopy(self.fs)
        other["title"] = "不应参与判同"
        other["calendar"][0]["secret"] = "秘密说明"
        same = self.history(other, self.path)
        self.assertEqual(same, original)
        first = self.page(original, 0, 2)
        self.assertEqual(self.page(same, 0, 2), first)
        other["calendar"][0]["note"] += "！"
        changed = self.page(self.history(other, self.path), 0, 2)
        self.assertEqual(len(changed["keys"]), 2)
        self.assertTrue(set(first["keys"]).isdisjoint(changed["keys"]))

    def test_hermit(self):
        self.fs["roster"][-1].update(name="仙人", origin="医院")
        self.fs["extra"]["limit"] = 0
        first = self.history(self.fs, self.path)
        self.fs["extra"]["limit"] = 10**80
        self.assertEqual(first, self.history(self.fs, self.path))
        candidates = self.page(first, 0, 2)["configs"]
        self.assertEqual(len(candidates), 2)
        for c in candidates:
            self.assertEqual(c["extra"]["limit"], "X")
            self.assertIn(("仙人", "医院"), [(r["name"], r["origin"]) for r in c["roster"]])
        for x in (0, 10**80):
            self.assert_fs_witnesses(first, candidates, x)

    def test_first_loop_deity(self):
        self.fs["roster"].append(dict(self.fs["roster"][-1], name="神灵", origin="神社"))
        self.fs["extra"]["loop"] = 1
        history = self.history(self.fs, self.path)
        edge = self.page(history, 5499, 2)
        self.assertEqual(edge["total"], 5500 + 32580)
        self.assertEqual(len(edge["configs"]), 2)
        for c in edge["configs"]:
            self.assertEqual(c["extra"]["loop"], 1)
            self.assertEqual([r["name"] for r in c["roster"]].count("神灵"), 1)
        self.assert_fs_witnesses(history, edge["configs"])

    def test_official_nine(self):
        # 随机访问正式样例所在页，用旧 scan 的完整键核对来源省写与身份分配。
        offsets = {"FS": 140, "BTX": 351, "BTX+": 495, "MZ": 136, "MC": 34645,
                   "HSA": 34342, "WM": 832597, "AHR": 3448957, "LL": 340213}
        fixtures = json.loads((ROOT / "tests/configs.json").read_text("utf8"))
        self.assertEqual({c["m"] for c in fixtures}, set(offsets))
        for c in fixtures:
            with self.subTest(module=c["m"]):
                path = self.path if c["m"] != "LL" else self.path[:2] + [
                    {"draw": {"order": "ABC"}}, "auto", "auto"]
                h = self.history(c, path)
                result = self.page(h, offsets[c["m"]])
                self.assertEqual(len(result["configs"]), 1)
                restored = result["configs"][0]
                restored["title"] = c["title"]
                for row, old in zip(restored["calendar"], c["calendar"]):
                    row["secret"] = old["secret"]
                keys = [ask(self.solver, op="scan", audience="0", history=h,
                            configs=[v], depth=len(path))["keys"] for v in (c, restored)]
                self.assertEqual(len(keys[0]), 1)
                self.assertEqual(*keys)
                if c["m"] == "MZ":
                    self.assertEqual(restored["calendar"][0]["event"], "MZ.E3")
                    other = self.page(h, offsets["MZ"] + 4)
                    self.assertEqual(other["configs"][0]["calendar"][0]["event"], "MZ.E8")

    def test_henchman_and_territory(self):
        self.fs["roster"][-1].update(name="手下", origin=None)
        self.fs["roster"].append(dict(self.fs["roster"][-1], name="大人物", origin="都市"))
        self.fs["extra"]["territory"] = "医院"
        choose = {"pick": {"group": ["J"], "arg": {"area": {"z": "学校"}}}}
        labels = self.path[:2] + [choose] + self.path[2:]
        h = self.history(self.fs, labels)
        self.fs["extra"]["territory"] = "神社"
        self.assertEqual(self.history(self.fs, labels), h)
        group = self.page(h, 0, 20)["configs"]
        self.assertEqual({c["extra"]["territory"] for c in group}, {"神社", "都市", "学校", "医院"})
        for c in group:
            self.assertIsNone(next(s["origin"] for s in c["roster"] if s["name"] == "手下"))

    def test_large_parameters_and_empty_calendar(self):
        self.fs.update(loops=10**35, days=10**30, calendar=[])
        h = self.history(self.fs, self.path)
        last = self.page(h)["total"] - 1
        c = self.page(h, last)["configs"][0]
        self.assertEqual(c["calendar"], [])
        self.assertEqual(c["extra"]["day"], self.fs["days"])
        self.assertEqual(c["extra"]["loop"], self.fs["loops"])
        self.assertEqual(self.page(h, last + 1)["configs"], [])

    def test_invalid_input(self):
        h = self.history(self.fs, self.path)
        self.assertEqual(h["messages"][-1][0], "手牌")
        bad = dict(h, initial=dict(h["initial"], secret={}))
        partial = dict(h, messages=h["messages"][:-1])
        duplicate = dict(h, messages=h["messages"] + [h["messages"][-1]])
        for invalid in (bad, partial, duplicate):
            self.assertIn("error", self.request(invalid))
        self.assertIn("error", self.request(h, audience="J"))
        self.assertIn("error", self.request(h, limit=0))
        req = dict(op="opening", history=h, audience="0", offset=0, limit=1)
        self.assertIn("error", ask(self.solver, **req, starts=[]))
        self.assertEqual(self.page(h), ask(self.solver, **req, round=1))
        # 保留末条手牌及全部角色，仅更改先前商议消息。
        changed = deepcopy(h)
        next(m for m in changed["messages"] if m[0] == "商议")[1] = ["一致放弃"]
        self.assertEqual(self.page(changed)["keys"], [])

    def test_ll_team(self):
        ll, path = fixture("LL")
        # 六张少女卡使第一组 LL.R1 的固定身份限制可满足。
        ll["loops"] = 2
        girls = [("偶像", "都市"), ("小女孩", "学校"), ("巫女", "神社"),
                 ("女学生", "学校"), ("班长", "学校"), ("大小姐", "学校")]
        for card, (name, area) in zip(ll["roster"], girls):
            card.update(name=name, origin=area)
        ll["calendar"][0]["actor"] = "偶像"
        abc = path + ["auto", "auto"]
        bac = path[:2] + [{"draw": {"order": "BAC"}}, "auto", "auto"]
        team = self.history(ll, abc, "team")
        other = self.history(ll, bac, "team")
        self.assertEqual(len(self.page(team, audience="team")["keys"]), 1)
        self.assertEqual(len(self.page(other[1], audience="1")["keys"]), 1)
        conflict = [team[0], other[1], team[2]]  # 两席同取 A
        self.assertEqual(self.page(conflict, audience="team")["keys"], [])
        # 只改轮数，原 LL.R12 剧本将于首轮授予希望。首个规则组合没有 LL.R12。
        ll["loops"] = 1
        grants = self.history(ll, abc, "team")
        self.assertTrue(any(m[0] == "授予" for m in grants[0]["messages"]))
        self.assertEqual(self.page(grants, audience="team")["keys"], [])


if __name__ == "__main__":
    unittest.main()
