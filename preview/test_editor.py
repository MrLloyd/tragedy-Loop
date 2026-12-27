"""编剧目录只是输入提示。核对正式制作值、来源与日历字段的往返。"""
from copy import deepcopy
import json
from pathlib import Path
from unittest import TestCase

from .authoring import catalog, config, edit_draft


class EditorTest(TestCase):
    def setUp(self):
        self.samples = catalog()["modules"]
        self.book = json.loads(Path(__file__).with_name("authoring.json").read_text("utf8"))

    def draft(self, data, action="form", **args):
        return edit_draft(dict(data=data, action=action, form=True, **args))

    def test_every_preset_roundtrips(self):
        self.assertEqual(len(self.samples), 9)
        for module in self.samples:
            with self.subTest(module=module):
                source = self.book["presets"][module][0]
                result = self.draft(self.samples["FS"]["sample"], "preset", module=module)
                raw, sheet = result["data"], result["form"]
                self.assertEqual(config(raw), source)
                self.assertEqual([r["value"] for r in sheet["rules"]], [source["y"], *source["x"]])
                for row in sheet["rules"]:
                    kind = self.book["modules"][module]["rules"][row["value"]][0]
                    self.assertEqual([key for key,_ in row["items"]],
                                     [key for key, r in self.book["modules"][module]["rules"].items()
                                      if r[0] == kind])
                for index, row in enumerate(sheet["cards"]):
                    options = row["role"]
                    value = options["value"]
                    self.assertIn(value, [k for k,_ in options["items"]])
                    selected = self.draft(raw, "role", index=index, value=value)
                    self.assertEqual(config(selected["data"]), source)
                self.assertEqual(sheet["calendar"][0]["actors"][1:],
                                 [*raw["sec"]["roster"], *self.book["boards"]])

    def test_actor_not_guessed(self):
        fs = self.samples["FS"]["sample"]
        original = deepcopy(fs)
        result = self.draft(fs, "addEvent", key="FS.E1")
        self.assertEqual(fs, original)
        self.assertEqual(result["data"]["sec"]["events"]["2"], ["FS.E1", "", ""])
        self.assertEqual(result["form"]["calendar"][1]["actor"], "")
        self.assertEqual(config(result["data"])["calendar"][1]["actor"], "")
        changed = self.draft(result["data"], "person", index=0, name="住院患者")
        self.assertEqual(changed["data"]["sec"]["events"]["1"][1], "医生")
        self.assertEqual(changed["form"]["calendar"][0]["actor"], "医生")
        self.assertNotIn("医生", changed["data"]["sec"]["roster"])

    def test_move_day_and_keep_hidden_fields(self):
        mz = self.samples["MZ"]["sample"]
        mz["pub"]["calendar"]["1"][1] = "公开备注"
        mz["sec"]["events"]["1"][2] = "秘密备注"
        result = self.draft(mz, "eventDay", day=1, value=3)
        self.assertEqual(result["data"]["pub"]["calendar"], {"3":["自杀","公开备注"]})
        self.assertEqual(result["data"]["sec"]["events"], {"3":["MZ.E3","医生","秘密备注"]})
        self.assertEqual(result["form"]["calendar"][0]["event"], "MZ.E3")
        self.assertEqual(result["form"]["calendar"][0]["title"], "自杀")
        removed = self.draft(result["data"], "removeEvent", day=3)
        self.assertFalse(removed["form"]["calendar"])
        self.assertFalse(config(removed["data"])["calendar"])

    def test_origin_and_copy_controls(self):
        fs = self.samples["FS"]["sample"]
        copy = self.draft(fs, "person", index=-1, name="模仿犯")
        self.assertIn("note", copy["form"]["cards"][-1]["role"])
        self.assertNotIn("模仿犯", copy["data"]["sec"]["roles"])
        hire = self.draft(copy["data"], "person", index=-1, name="手下")
        self.assertIn("note", hire["form"]["cards"][-1]["origin"])
        self.assertIsNone(config(hire["data"])["roster"][-1]["origin"])
        hermit = self.draft(hire["data"], "person", index=-1, name="仙人")
        self.assertEqual(hermit["form"]["cards"][-1]["origin"]["items"], ["神社","医院"])

    def test_incomplete_draft_keeps_input(self):
        fs = self.samples["FS"]["sample"]
        fs["sec"]["extras"] = {"b":99}
        result = self.draft(fs)
        self.assertTrue(result["form"]["warning"])
        self.assertEqual(result["data"], fs)
        self.assertEqual(config(result["data"])["extra"], {"b":99})
