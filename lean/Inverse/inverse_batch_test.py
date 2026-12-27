"""批量提交协议与错误路径，替身只负责记录 JSON 请求。"""
import copy
import json
from pathlib import Path
import subprocess
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from inverse_batch import SOLVER, scan


class BatchTest(unittest.TestCase):
    def setUp(self):
        self.req = dict(template={"title": "", "calendar": [{"secret": ""}]},
                        fields=[dict(path=["title"], values=["甲", "乙"]),
                                dict(path=["calendar", 0, "secret"], values=["一", "二", "三"])],
                        audience="1", history={"messages": []}, depth=0)
        self.sent = []

    def send(self, query):
        self.sent.append(query)
        return dict(keys=["重复", str(len(self.sent)), "重复"], complete=False)

    def test_product(self):
        original = copy.deepcopy(self.req)
        result = scan(self.req, 4, self.send)
        self.assertEqual(original, self.req)
        self.assertEqual(result, dict(keys=["重复", "1", "2"], complete=False, submitted=6))
        self.assertEqual([len(q["configs"]) for q in self.sent], [4, 2])
        self.assertEqual([(c["title"], c["calendar"][0]["secret"])
                          for q in self.sent for c in q["configs"]],
                         [(a, b) for a in "甲乙" for b in "一二三"])
        for q in self.sent:
            self.assertEqual(q, dict(op="scan", audience="1", history={"messages": []},
                                     depth=0, configs=q["configs"]))

    def test_empty(self):
        self.req["fields"][0]["values"] = []
        self.assertEqual(scan(self.req, 1, self.send), dict(keys=[], complete=False, submitted=0))
        self.assertEqual(self.sent, [])
        self.req["fields"] = []
        self.assertEqual(scan(self.req, 1, self.send)["submitted"], 1)
        self.assertEqual(self.sent[0]["configs"], [self.req["template"]])

    def test_bad_input(self):
        for path in ([], ["missing"], ["calendar", False], ["calendar", -1],
                     ["calendar", 1], ["calendar"], ["title"]):
            fields = self.req["fields"] + [dict(path=path, values=[])]
            with self.assertRaises(ValueError):
                scan(dict(self.req, fields=fields), 1, self.send)
        for changes in (dict(audience="J"), dict(depth=-1), dict(depth=True)):
            with self.assertRaises(ValueError):
                scan(dict(self.req, **changes), 1, self.send)
        self.assertEqual(self.sent, [])

    def test_bad_reply(self):
        for bad in (dict(error="冲突"), dict(keys=["a"]), dict(keys=[], complete=True),
                    dict(keys=[1], complete=False), []):
            replies = iter([dict(keys=["先前成功"], complete=False), bad])
            with self.assertRaises(ValueError):
                scan(self.req, 3, lambda _: next(replies))

    @unittest.skipUnless(SOLVER.exists(), "须先构建 solver")
    def test_executables(self):
        root = Path(__file__).resolve().parents[1]
        opening = (root / "tests/FS.jsonl").read_text("utf-8").splitlines()[0]
        lines = opening + '\n{"op":"observe","seat":"0","id":0}\n'
        observed = subprocess.check_output([SOLVER.with_name("forward.exe")],
                                           input=lines, encoding="utf-8")
        request = dict(template=json.loads(opening)["config"], fields=self.req["fields"],
                       history=json.loads(observed.splitlines()[1])["ok"], audience="0", depth=0)
        request["fields"][0]["values"].append("甲")
        response = subprocess.check_output(
            [sys.executable, "-B", root / "inverse_batch.py", "--batch-size", "2"],
            input=json.dumps(request, ensure_ascii=False), encoding="utf-8")
        result = json.loads(response)
        self.assertEqual(result["submitted"], 9)
        self.assertEqual(len(set(result["keys"])), 6)
        self.assertEqual(len(result["keys"]), 6)
        self.assertIs(result["complete"], False)


if __name__ == "__main__":
    unittest.main()
