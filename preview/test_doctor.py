"""从 FS 编辑器和真实手牌核对医生①（友好 2）的授权、同区目标和两阶段次数。

依据为医生卡 a43b6f1d6f19cac0、FAQ f3d68c7fcab54bb4、G7 与 K2。
在仓库根目录执行 python -B -m unittest preview.test_doctor。
"""
import unittest

from preview.adapter import Session


class DoctorTest(unittest.TestCase):
    def setUp(self):
        self.table = Session()
        self.addCleanup(self.table.close)

    def request(self, op, **args):
        return self.table.handle(dict(op=op, **args))

    def option(self, view, name):
        return self.request("pick", index=view["offset"] + view["options"].index(name))

    def finish(self, view):
        end = next(x for x in view["skills"] if x["name"] == "结束")
        return self.request("pick", index=end["direct"])

    def play(self, view, *cards):
        pairs = [[view["cards"].index(name + "  #1"), target] for name, target in cards]
        return self.request("cards", pairs=pairs)

    def stage_five(self, *, mastermind=True, patient=True, count=2):
        data = self.request("catalog")["modules"]["FS"]["sample"]
        if patient:
            data = self.request("draft", action="person", index=-1, name="住院患者", data=data)
        roles = data["sec"]["roles"]
        self.assertEqual((roles["医生"],roles["职员"]), ("亲友","主谋"))
        if mastermind:
            roles["医生"], roles["职员"] = roles["职员"], roles["医生"]
        view = self.request("start", data=data)
        view = self.option(view, "主人公 1")
        view = self.option(view, "继续本轮")
        view = self.finish(view)
        view = self.play(view, ("不安+1","男学生"), ("密谋+1","都市"), ("横向移动","神社"))
        view = self.play(view, (f"友好+{count}","医生"))
        view = self.play(view, ("友好+1","神社"))
        view = self.play(view, ("友好+1","学校"))
        self.assertEqual((view["phase"],view["group"]), (5,["J"]))
        self.assertEqual(view["stats"]["医生"]["友"], count)
        hospital = {a for a, zone, dead in view["board"] if not dead and zone == "医院"}
        self.assertEqual(hospital, {"医生","住院患者"} if patient else {"医生"})
        return view

    def doctor(self, view):
        return {item["name"]: i for i, item in enumerate(view["skills"])
                if "医生" in item["name"] and "友好" in item["name"]}

    def choices(self, view):
        skills = self.doctor(view)
        self.assertEqual(len(skills), 2)
        result = {}
        for action in ("放置不安","移除不安"):
            i, = [i for name, i in skills.items() if action in name]
            page = self.request("page", page=0, skill=i)
            self.assertEqual(page["options"], ["住院患者"])
            self.assertFalse(page["more"])
            result[action], = page["indices"]
        return result

    def test_friend_not_authorized(self):
        # 有友好 2 和同区目标，但亲友没有无视友好。
        view = self.stage_five(mastermind=False)
        self.assertFalse(self.doctor(view))
        self.choices(self.finish(view))

    def test_default_fs(self):
        view = self.stage_five(mastermind=False, patient=False)
        self.assertFalse(self.doctor(view))
        self.assertFalse(self.doctor(self.finish(view)))

    def test_cannot_target_self(self):
        view = self.stage_five(patient=False)
        self.assertFalse(self.doctor(view))
        self.assertFalse(self.doctor(self.finish(view)))

    def test_below_threshold(self):
        view = self.stage_five(count=1)
        self.assertFalse(self.doctor(view))
        self.assertFalse(self.doctor(self.finish(view)))

    def test_author_then_leader(self):
        view = self.stage_five()
        place = self.choices(view)["放置不安"]
        view = self.request("pick", index=place)
        self.assertEqual((view["phase"],view["group"]), (5,["J"]))
        self.assertEqual(view["stats"]["住院患者"]["不安"], 1)
        self.assertFalse(self.doctor(view))
        view = self.finish(view)
        self.assertEqual((view["phase"],view["group"]), (6,[0]))
        remove = self.choices(view)["移除不安"]
        view = self.request("pick", index=remove)
        self.assertEqual(view["group"], ["J"])
        self.assertCountEqual(view["options"], ["接受","拒绝"])
        view = self.option(view, "接受")
        self.assertFalse(self.doctor(view))
        self.assertEqual(view["stats"].get("住院患者",{}).get("不安",0), 0)
        self.assertEqual(view["stats"]["医生"]["友"], 2)
        statements = [text for kind, text in view["news"] if kind == "友好声明"]
        self.assertEqual(len(statements), 2)
        for text in statements:
            self.assertIn("医生", text)
            self.assertIn("住院患者", text)

    def test_empty_removal_still_completes(self):
        # 目标存在，当前不安为零。移除的物理效果为空，仍消耗阶段次数。
        view = self.stage_five()
        remove = self.choices(view)["移除不安"]
        after = self.request("pick", index=remove)
        self.assertEqual(after["stats"], view["stats"])
        self.assertFalse(self.doctor(after))
        self.choices(self.finish(after))
