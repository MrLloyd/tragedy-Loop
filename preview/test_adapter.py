"""不加载页面或浏览器，直接核对测试台 JSON 接口。"""
import json
import unittest

from preview import adapter


def request(op, **args):
    return json.loads(adapter.api(json.dumps(dict(op=op, **args))))


class TestAdapter(unittest.TestCase):
    def setUp(self):
        self.data = request("catalog")["modules"]["FS"]["sample"]
        self.view = request("start", data=self.data)

    def test_manual_and_undo(self):
        self.assertTrue(self.view["canDemo"])
        self.assertIn("error", request("undo"))
        manual = request("pick", index=self.view["offset"])
        self.assertFalse(manual["canDemo"])
        self.assertIn("error", request("demo"))
        self.assertTrue(request("undo")["canDemo"])
        self.assertEqual(request("demo")["turn"], 2)

    def test_draft_is_independent(self):
        state = adapter.history[-1]
        draft = request("draft", action="distribute", data=self.data)
        self.assertIn("roles", draft["sec"])
        changed = request("draft", action="person", index=0, data=draft)
        self.assertEqual(changed["sec"]["roster"], self.data["sec"]["roster"][1:])
        self.assertIs(adapter.history[-1], state)
        self.assertEqual(request("page", page=0), self.view)

    def test_rejected_input_keeps_turn(self):
        old = adapter.history[-1]
        self.assertIn("error", request("pick", index=-1))
        self.data["pub"]["loops"]=0
        self.assertIn("error", request("start",data=self.data))
        self.assertIs(adapter.history[-1],old)
        self.assertEqual(request("page",page=0),self.view)

    def test_native_only(self):
        from unittest.mock import patch
        from pathlib import Path
        with patch("preview.native.EXE", Path("missing-engine.exe")):
            self.assertIn("error",request("start",data=self.data))
        with patch("preview.native.EXE", Path(__file__)):
            self.assertIn("error",request("start",data=self.data))
        self.assertEqual(request("page",page=0),self.view)

    def test_independent_tables(self):
        from preview.room import Room
        first,other = Room(),Room()
        try:
            self.assertNotEqual(first.session.engine.proc.pid,other.session.engine.proc.pid)
            first.request(0,dict(op="pick",index=0,version=first.version))
            self.assertEqual(first.view(0)["view"]["pc"],"商议")
            self.assertEqual(other.view(0)["view"]["pc"],"选队长")
        finally:
            first.session.close()
            other.session.close()
