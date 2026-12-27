"""基础规则 4.3–4.5，区分暗置行动牌和版图接收指示物。"""
import unittest
from preview.adapter import Session, catalog


class BoardPlacementTest(unittest.TestCase):
    def test_board_accepts_cards_but_only_keeps_plot(self):
        game = Session()
        self.addCleanup(game.close)
        game.start(catalog()["modules"]["FS"]["sample"])
        for _ in range(3):
            view = game.handle(dict(op="demo"))
        for moves in [
            [("不安+1","医院"),("密谋+1","都市"),("横向移动","神社")],
            [("友好+2","学校")],[("友好+1","医院")],[("友好+1","医生")]
        ]:
            pairs = [[view["cards"].index(card+"  #1"),zone] for card,zone in moves]
            view = game.handle(dict(op="cards",pairs=pairs))
        self.assertEqual(view["phase"],5)
        self.assertEqual(view["stats"]["都市"]["密"],1)
        self.assertEqual(view["stats"]["医生"]["友"],1)
        for zone in ("医院","学校","都市","神社"):
            for kind in ("友","不安"):
                self.assertEqual(view["stats"].get(zone,{}).get(kind,0),0)
