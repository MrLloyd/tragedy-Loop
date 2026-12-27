import unittest
from .views import skills


def label(kind,*args):
    return {"pick":{"arg":{"choice":{"name":kind,"args":list(args)}}}}


class SkillMenuTest(unittest.TestCase):
    def test_names_and_indices(self):
        rows = [label("结束"),label("能力","职员","密","都市","职员"),
                label("友好","男学生","1","学校","","女学生"),
                label("能力","职员","密","都市","都市"),
                label("能力","FS.R6","密","","医院"),
                label("友好","偶像","2","学校","","男学生"),
                label("友好","医生","2","医院","")]
        menu = skills(rows,None,0)["skills"]
        self.assertEqual(menu[0]["direct"],0)
        self.assertIn("职员 · 主谋 · 放置密谋",menu[1]["name"])
        self.assertIn("男学生 · 友好能力 1",menu[2]["name"])
        self.assertEqual(menu[3]["name"],"流言四起 · 放置密谋")
        self.assertIn("偶像 · 友好能力 2",menu[4]["name"])
        self.assertEqual(menu[5]["direct"],6)
        self.assertEqual(skills(rows,1,0)["options"],["职员","都市"])
        self.assertEqual(skills(rows,1,0)["indices"],[1,3])
        self.assertEqual(skills(rows,2,0)["options"],["女学生"])

    def test_separate_sign_and_origin(self):
        rows = [label("友好","医生","1",zone,"","护士",sign)
                for zone in ["医院","学校"] for sign in ["-1","1"]]
        menu = skills(rows,None,0)["skills"]
        self.assertEqual(len(menu),4)
        for i,item in enumerate(menu):
            self.assertIn("放置不安" if i%2 else "移除不安",item["name"])
            self.assertEqual(skills(rows,i,0)["options"],["护士"])
            self.assertEqual(skills(rows,i,0)["indices"],[i])
