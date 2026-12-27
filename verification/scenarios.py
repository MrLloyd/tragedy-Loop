"""按正式条目顺序核对场景与可执行证据。"""

import io
import unittest
from contextlib import redirect_stdout

from .catalog import ROOT, rows
from .replay import main as replay
from .structure import validate

CASES = [
    ("负测", "structure.missing structure.boundary"),
    ("局部", "algebra.hospital frontiers.hospital_visible"),
    ("负测", "engine.negative"),
    ("负测", "engine.negative"),
    ("开局", "values.tables frontiers.scope"),
    ("开局及负测", "frontiers.scope"),
    ("局部", "algebra.priority"),
    ("负测", "config.diagnostics"),
    ("负测", "config.diagnostics"),
    ("合法前缀", "engine.ll"),
    ("开局", "config.opening paths.replay"),
    ("开局及负测", "config.opening"),
    ("合法路径", "ending.q1 paths.replay"),
    ("整场及局部", "paths.replay ending.exit"),
    ("局部", "ending.exit"),
    ("局部", "ending.exit"),
    ("合法前缀", "actions.day"),
    ("局部", "interactions.refuse_and_retry"),
    ("合法前缀", "frontiers.actual_flip"),
    ("整场及局部", "modules.mz paths.replay"),
    ("局部", "algebra.hospital frontiers.guard_twice"),
    ("局部", "interactions.call"),
    ("局部", "interactions.hunt"),
    ("局部", "actions.bans"),
    ("局部", "interactions.hsa"),
    ("局部", "algebra.counts"),
    ("局部", "interactions.wm"),
    ("局部", "interactions.ahr"),
    ("整场及局部", "interactions.fragment paths.replay"),
    ("整场", "paths.replay"),
    ("局部", "interactions.ll_lock"),
    ("整场", "paths.replay"),
    ("整场", "paths.replay verification.replay"),
    ("负测", "structure.missing config.diagnostics"),
    ("负测", "structure.missing"),
    ("局部及负测", "interactions.ahr algebra.priority"),
    ("负测及重试", "engine.negative interactions.refuse_and_retry"),
]
ENGINE = [
    ("局部", "structure.real"),
    CASES[34],
    CASES[8],
    ("开局及负测", "config.opening paths.replay"),
    ("合法前缀", "engine.opening"),
    ("局部", "frontiers.reselect combine.parameters"),
    CASES[9],
    CASES[1],
    ("合法前缀及局部", "multiday.audit_q3 algebra.move"),
    CASES[25],
    CASES[16],
    CASES[17],
    CASES[22],
    ("局部", "interactions.curse"),
    CASES[18],
    ("局部", "frontiers.joint_event combine.parameters"),
    CASES[26],
    ("整场及局部", "paths.replay ending.exit"),
    ("合法路径", "ending.q1 frontiers.exhaust"),
    ("整场", "paths.replay ending.ll_answer verification.replay"),
    CASES[32],
    ("负测及重试", "engine.negative structure.missing interactions.refuse_and_retry"),
]
EXPECTED = [
    "按 BTX+.I9、BTX.I8、FS.I6 依次展开，三个调用者均执行独处杀害",
    "删除 +配 时制作、初态、前轮读取及 +答 均报告依赖缺失",
    "多选 X 冲突、缺秘密表缺输入、单本特规范围外",
    "八种开关公开且固定，LL 无开关，秘密表仅给 J",
    "首队长恰三条边，单独公开队长，拒绝 J 代选和自动输入",
    "单目标补选仍由玩家指定，已锁定且合法则自动，空消息不增加观察",
    "六个双射，重复字母非法，只有接收者可见",
    "护卫耗尽，医生和从者死，大小姐活，主死同批",
    "729 个元组中保留 81 个，禁行仍分别保留来源",
    "有效量为 1、1、0，移除无实友不产生公告",
    "主人公可覆盖 J 的位置，不能覆盖同侧，商议关闭",
    "拒绝不记完成，返回域仍可选",
    "槽为二，发生一次，无完成，不清不安",
    "取下后回库存，护卫不阻止取下，立即结束则不开始取下",
    "暗置仅原主区分，翻开四席区分，截回恢复",
    "两个代理选择只向各自席位投影",
    "首次全死及主死，已有发生史不重复",
    "FS 续轮，WM 槽四依开关分流",
    "首轮未登场亦有四键 36 项，首答错误 J 胜",
    "C 对则 2 胜，错才公开资格，0 与 1 胜",
    "19 局逐步一致，篡改首步消息定位到 FS 第一条边",
    "空域、多结果、裁定缺项和纯自动环被拒绝，合法重试保留",
]


class Result(unittest.TestResult):
    def __init__(self):
        super().__init__()
        self.ok = set()

    def addSuccess(self, test):
        super().addSuccess(test)
        path, _, name = test.id().rsplit(".", 2)
        self.ok.add(path.split(".")[-1][5:] + "." + name[5:])


def main():
    problems = validate()
    if problems:
        raise SystemExit(str(problems))
    result = Result()
    unittest.defaultTestLoader.discover(str(ROOT / "tests"), top_level_dir=str(ROOT)).run(result)
    if not result.wasSuccessful() or result.skipped:
        raise SystemExit(str(result.failures + result.errors + result.skipped))
    with redirect_stdout(io.StringIO()):
        replay()
    result.ok.add("verification.replay")
    spec = ROOT / "openspec/changes/implement-forward-rule-engine/specs/forward-rule-engine/spec.md"
    if not spec.exists():
        spec = ROOT / "openspec/specs/forward-rule-engine/spec.md"
    names = [
        s.split(": ", 1)[1]
        for s in spec.read_text("utf8").splitlines()
        if s.startswith("#### Scenario: ")
    ]
    math = [(v[1], v[3]) for _, v in rows("coverage/scenarios") if v[0].isdigit()]
    if len(names) != 22 or len(math) != 37:
        raise ValueError("条目数改变")
    print("# 正向引擎场景核对\n")
    print(
        f"运行 `python -B -m verification.scenarios`，通过 {result.testsRun} 项测试及[逐步复算](forward-replay.md)。短名 `engine.ll` 指 tests/test_engine.py 中的 test_ll。实际栏仅在所列断言全部执行通过后给出。负测符合指成功检出预定错误。\n"
    )
    for title, records, checks in [
        ("数学场景及补充代入", math, CASES),
        ("本次引擎规格", zip(names, EXPECTED, strict=True), ENGINE),
    ]:
        print("## " + title + "\n")
        print("|号|场景|输入类型|预期|实际|证据|\n|---|---|---|---|---|---|")
        for n, ((label, expect), (kind, ids)) in enumerate(zip(records, checks, strict=True), 1):
            if n == 21 and checks is ENGINE:
                ids += " evidence.transcript_difference"
            missing = set(ids.split()) - result.ok
            if missing:
                raise ValueError(label, missing)
            print(f"|{n}|{label}|{kind}|{expect}|符合|{ids}|")
        print()
    print(
        "补充条件已列入对应行，包括 5 的逐席初见、6 的扩展手牌、7 的独立命题、19 的前缀截回、22 的两名平民、24 的三个槽代入、26 的实际减友、29 的首轮和 36 的三个身份。"
    )


if __name__ == "__main__":
    main()
