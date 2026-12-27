"""核对 F3 身份、G2 修正和 F4 逐席消息。所有输入均由正式程序处理。"""
import unittest

from .adapter import Session
from .authoring import catalog
from .room import Room, html


class PerspectiveTest(unittest.TestCase):
    def setUp(self):
        self.game=Session()
        self.addCleanup(self.game.close)

    def send(self, op, **args):
        return self.game.handle(dict(op=op, **args))

    def test_solo_wait_and_switch(self):
        original=self.send("start",data=catalog()["modules"]["FS"]["sample"])
        self.assertEqual(original["private"],{"0":[]})
        self.assertNotIn("characters",original)
        author=self.send("page",viewer="J")
        self.assertEqual(author["pc"],"等待")
        self.assertEqual(author["private"],{"J":[]})
        roles=author["characters"]
        self.assertEqual(set(roles),{"医生","女学生","男学生","职员"})
        self.assertEqual({r["loc"] for r in roles.values()},{"候场"})
        self.assertFalse(roles["医生"]["ignore"])
        self.assertTrue(roles["职员"]["ignore"])
        self.assertFalse(author["canDemo"])
        with self.assertRaises(ValueError):
            self.send("pick",viewer="J",index=0)
        self.assertEqual(self.send("page"),original)
        self.send("pick",viewer=1,index=0)
        current=self.send("pick",viewer=2,index=0)
        self.assertEqual(current["viewer"],2)
        self.assertEqual(current["pc"],"等待")
        self.assertNotIn("characters",current)
        self.assertEqual(list(current["private"]),["2"])
        active=self.send("page")
        self.assertEqual(active["viewer"],"J")
        self.assertEqual(active["characters"]["医生"]["loc"],"医院")
        self.assertEqual(active["turn"],current["turn"])
        self.assertEqual(list(active["private"]),["J"])
        self.assertIn("手牌",[k for k,_ in active["private"]["J"]])

    def test_seat_tokens_and_private_letters(self):
        page=html().decode()
        self.assertNotIn('id="viewer"',page)
        self.assertNotIn("/solo",page)
        room=Room()
        self.addCleanup(room.session.close)
        with self.assertRaises(PermissionError):
            room.request(0,dict(op="view",viewer="J"))
        room.request("J",dict(op="start",data=room.catalog["modules"]["LL"]["sample"],setup=room.setup))
        room.request(0,dict(op="pick",index=0,version=room.version))
        letters=[]
        for viewer in ("J",0,1,2):
            payload=room.request(viewer,dict(op="view"))
            view=payload["view"]
            self.assertEqual(list(view["private"]),[str(viewer)])
            self.assertEqual("sec" in payload["data"],viewer=="J")
            self.assertEqual("characters" in view,viewer=="J")
            for raw in ("roleMap","zones","stack","letters","log"):
                self.assertNotIn(raw,view)
            if viewer=="J":
                self.assertNotIn("字母",str(payload))
            else:
                letter,=[text for k,text in view["private"][str(viewer)] if k=="字母"]
                letters.append(letter)
        self.assertEqual(len(set(letters)),3)

    def test_dynamic_role_and_undo(self):
        # BTX.R8。两张不安牌到 2，传谣人再加 1。制作身份始终为平民。
        data=catalog()["modules"]["BTX"]["sample"]
        data["sec"]["x"][0]="BTX.R8"
        data=self.send("draft",data=data,action="person",index=1,name="男学生")
        view=self.send("start",data=data)
        for name in ("主人公 1","继续本轮"):
            view=self.send("pick",index=view["options"].index(name))
        end=next(x for x in view["skills"] if x["name"]=="结束")
        view=self.send("pick",index=end["direct"])
        for row in ((("不安+1","女学生"),("密谋+2","医院"),("横向移动","神社")),
                    (("不安+1","女学生"),),(("友好+1","神社"),),(("友好+1","学校"),)):
            pairs=[[view["cards"].index(k+"  #1"),a] for k,a in row]
            view=self.send("cards",pairs=pairs)
        before=view["characters"]["女学生"]
        self.assertEqual((before["role"],before["tokens"]["不安"]),("平民",2))
        skill=next(i for i,x in enumerate(view["skills"]) if "传谣人" in x["name"])
        targets=self.send("page",skill=skill)
        after=self.send("pick",index=targets["indices"][targets["options"].index("女学生")])
        changed=after["characters"]["女学生"]
        self.assertEqual((changed["role"],changed["tokens"]["不安"]),("杀人狂",3))
        self.assertEqual(changed["made"],{"front":"平民","back":None})
        self.assertNotIn("characters",self.send("page",viewer=1))
        self.assertEqual(self.send("undo")["characters"]["女学生"],before)

    def test_extra_entity(self):
        data=catalog()["modules"]["FS"]["sample"]
        data=self.send("draft",data=data,action="person",index=1,name="临时工")
        initial=self.send("start",data=data,viewer="J")["characters"]
        self.assertEqual(initial["临时工"]["made"]["front"],"主谋")
        self.assertIsNone(initial["临时工？"]["made"])
        self.send("pick",index=0)
        roles=self.send("pick",index=0)["characters"]
        self.assertEqual(roles["临时工"]["role"],"平民")
        self.assertEqual(roles["临时工"]["made"]["front"],"主谋")
        self.assertEqual(roles["临时工？"]["role"],"主谋")
        self.assertEqual(roles["临时工？"]["loc"],"候场")

