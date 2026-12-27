"""界面不裁定输入，直接对照正式程序。"""
from unittest import TestCase
from unittest.mock import patch
from preview.adapter import Session, catalog


class InputOutputTest(TestCase):
    def setUp(self):
        self.session = Session()
        self.addCleanup(self.session.close)

    def test_duplicate_input_reaches_engine(self):
        s = self.session
        s.start(catalog()["modules"]["FS"]["sample"])
        for _ in range(3):
            panel = s.handle(dict(op="demo"))
        turn = s.history[-1]
        with patch.object(s.engine,"call",wraps=s.engine.call) as call:
            with self.assertRaises(ValueError):
                s.handle(dict(op="cards",pairs=[[0,z] for z in panel["targets"][:3]]))
            self.assertEqual(call.call_args.args,("expand",))
            cards = call.call_args.kwargs["labels"][0]["pick"]["arg"]["play"]["cards"]
            self.assertEqual(cards,[cards[0]]*3)
        self.assertIs(s.history[-1],turn)

    def test_ll_projection_matches_engine_domain(self):
        s = self.session
        s.start(catalog()["modules"]["LL"]["sample"])
        while s.can_demo() and s.history[-1].pc!="C推理":
            s.handle(dict(op="demo"))
        t=s.history[-1]
        self.assertEqual(t.pc,"C推理")
        # 此样例仅一天，可逐项核对；生产环境不枚举整组积域。
        domain=s.engine.call("domain",id=t.id)
        self.assertEqual(t.domain["group"],domain["group"])
        self.assertEqual(t.domain["discussion"],domain["discussion"])
        self.assertEqual(t.days,[1])
        self.assertEqual(t.people,[label["pick"]["arg"]["choice"]["args"][0]
                                   for label in domain["labels"]])
