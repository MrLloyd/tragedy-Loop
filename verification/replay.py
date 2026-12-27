"""先推演全部输入，随后才加载独立复算预期。"""

from dataclasses import replace
from itertools import combinations, permutations

from forward.engine import enabled, initialize, observe, step
from forward.values import P

from .checks import Difference
from .inputs import example, paths, run_path


class Mismatch(AssertionError):
    def __init__(self, diff):
        self.diff = diff
        super().__init__(
            f"{diff.path} 第 {diff.step} 步 {diff.formula} {diff.field} "
            f"预期 {str(diff.expected)[:250]} 实际 {str(diff.actual)[:250]}"
        )


def placements(expected, domain, check):
    # 手中实例子集和目标排列分别编号。以位图检查双射，独立于实际枚举次序。
    card_index = {x: i for i, x in enumerate(combinations(sorted(expected.hand), expected.count))}
    positions = {x: i for i, x in enumerate(permutations(sorted(expected.targets), expected.count))}
    flags = bytearray(len(card_index) * len(positions))
    for label in domain:
        check("标签类别", (domain.mode, domain.group), (label.kind, label.group))
        cards = tuple(sorted(label.value))
        targets = tuple(label.value[c] for c in cards)
        if cards not in card_index or targets not in positions:
            check("放牌域", expected, label)
        index = card_index[cards] * len(positions) + positions[targets]
        if flags[index]:
            check("重复标签", None, label)
        flags[index] = 1
    if 0 in flags:
        i, j = divmod(flags.index(0), len(positions))
        check("遗漏放牌", dict(zip(tuple(card_index)[i], tuple(positions)[j])), None)
    return len(flags)


def verify(key, actual):
    from .reference import Placement, Transcript

    ref = Transcript(*key).expand()
    path = key[0] + (" D" + str(key[1]) if key[1] is not None else "") + (" 对照" if key[2] else "")
    i = 0
    formula = "F3"

    def check(field, x, y):
        if x != y:
            raise Mismatch(Difference(path, i, formula, field, x, y))

    observed = initialize(example(*key[:2]))
    expected = ref.initial
    check("初态", expected, observed)
    histories = ref.seen
    for seat in P:
        check(f"初见 {seat}", tuple(histories[seat]), observe(observed, seat))
    size = 0
    batch = 0
    for i, (edge, attributes) in enumerate(zip(ref.s.log, ref.domains, strict=True), 1):
        p = edge.timing
        pc = edge.source.pc
        if pc == "提交":
            batch += 1
        rule = {
            1: "G5",
            2: "G6",
            3: "G6",
            4: "G6",
            5: "G7",
            6: "G7",
            7: "G8",
            8: "G9",
            9: "G9",
            "轮末": "G11",
            "决战准备": "G11",
            "答题": "G9",
            "C推理": "LL",
        }.get(p.phase, "G5")
        formula = f"{rule} 轮{p.loop} 日{p.day} 阶段{p.phase} {pc} 第{batch}批"
        domain = enabled(observed)
        mode, group, discussion, values = attributes
        check("模式", mode, domain.mode)
        check("控制方", group, domain.group)
        check("商议集", discussion, domain.discussion)
        if isinstance(values, Placement):
            size += placements(values, domain, check)
        else:
            opts = list(domain)
            check("完整域", {type(edge.label)(mode, group, x) for x in values}, set(opts))
            check("重复项", len(values), len(opts))
            size += len(opts)
        check("边存在", True, i <= len(actual.log))
        other = actual.log[i - 1]
        check("标签", edge.label, other.label)
        check("直接成员", True, edge.label in domain)
        for name in ("source", "timing", "records", "messages"):
            check(name, getattr(edge, name), getattr(other, name))
        check("差分键", edge.delta.keys(), other.delta.keys())
        for name, change in edge.delta.items():
            for f, v in vars(change).items():
                check("差分." + name + "." + f, v, getattr(other.delta[name], f))
        expected = replace(expected, **edge.delta, log=expected.log + (edge,))
        observed, msgs = step(observed, other.label)
        check("返回串", edge.messages, msgs)
        check("本步日志", edge, observed.log[-1])
        check("日志长度", i, len(observed.log))
        for field in ("c", "b", "p", "h", "q"):
            check(field, getattr(expected, field), getattr(observed, field))
        for seat in P:
            histories[seat].extend((k, v) for audience, k, v in edge.messages if seat in audience)
            check(f"席位 {seat} 观察", tuple(histories[seat]), observe(actual, seat, i))
    check("总步数", i, len(actual.log))
    check("胜者", ref.s.q.winner, actual.q.winner)
    check("全状态", ref.s, actual)
    domain = enabled(actual)
    check(
        "终局",
        ("终局", frozenset(), frozenset(), []),
        (domain.mode, domain.group, domain.discussion, list(domain)),
    )
    winners = "、".join(map(str, sorted(actual.q.winner)))
    return path, i, batch, size, winners


def main():
    executions = [(key, run_path(*key)) for key in paths()]
    results = [verify(*pair) for pair in executions]
    print("# 整场逐步复算\n")
    print(
        "运行 `python -B -m verification.replay`。先独立执行所有输入，再按 [第一组](math/coverage/blind-first.md)、[第二组](math/coverage/blind-second.md) 及 G4 展开预期。每步核对完整标签域、控制与商议、标签、栈和状态差分、日志、输出、四席前缀及胜者。\n"
    )
    print("|路径|步骤|G4 提交|检查标签数|胜者|结果|\n|---|---:|---:|---:|---|---|")
    for row in results:
        print("|" + "|".join(map(str, row)) + "|通过|")
    print(
        f"\n共 {len(results)} 局，{sum(r[1] for r in results)} 步，逐项检查 {sum(r[3] for r in results)} 个合法标签。域按访问次数累计。每步只执行输入指定的边。"
    )
    print(
        "\n[独立展开](../verification/reference.py) 使用相同值类型及输入表。数学记录省略的控制帧按本库编码表示。放牌用实例子集与目标排列的二维索引逐项消去。各轮的请求、触发、空段、完成、快照与私有串分开构造。结果限于这些路径。"
    )


if __name__ == "__main__":
    main()
