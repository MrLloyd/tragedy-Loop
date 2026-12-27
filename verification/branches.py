"""Python 3.12 的逐语句实测清单。与数学分支清单分别审阅。"""

import ast
import io
import sys
import unittest
from collections import defaultdict

from .structure import ROOT, programs, validate


def coverage():
    seen = defaultdict(set)
    hook = sys.monitoring
    slot = hook.COVERAGE_ID
    root = str(ROOT / "forward")

    def mark(code, line):
        if code.co_filename.startswith(root):
            seen[code.co_filename].add(line)
        return hook.DISABLE

    hook.use_tool_id(slot, "forward-branches")
    try:
        hook.register_callback(slot, hook.events.LINE, mark)
        hook.set_events(slot, hook.events.LINE)
        tests = unittest.defaultTestLoader.discover(str(ROOT / "tests"), top_level_dir=str(ROOT))
        report = unittest.TextTestRunner(stream=io.StringIO()).run(tests)
        if not report.wasSuccessful() or report.skipped:
            raise RuntimeError(report.errors, report.failures, report.skipped)
    finally:
        hook.set_events(slot, 0)
        hook.register_callback(slot, hook.events.LINE, None)
        hook.free_tool_id(slot)
    return seen


def report(files, seen):
    # 模块导入、注释、纯类型定义与显式报错分开。对多行条件跟踪首个执行行。
    for module, source in sorted(files.items()):
        reached = seen[str(ROOT / "forward" / (module + ".py"))]
        tree = ast.parse(source)
        lines = source.splitlines()
        expected = set()
        for f in ast.walk(tree):
            if not isinstance(f, ast.FunctionDef):
                continue
            for node in ast.walk(f):
                if isinstance(
                    node,
                    (
                        ast.Assign,
                        ast.AugAssign,
                        ast.Return,
                        ast.For,
                        ast.While,
                        ast.If,
                        ast.Continue,
                        ast.Break,
                        ast.Match,
                        ast.Expr,
                    ),
                ):
                    if isinstance(node, ast.Expr) and isinstance(node.value, ast.Constant):
                        continue
                    pos = node.lineno
                    if isinstance(node, (ast.If, ast.While)):
                        pos = node.test.lineno
                    expected.add(pos)
        if expected:
            missed = sorted(expected - reached)
            yield module, len(expected), [(n, lines[n - 1].strip()) for n in missed]


def main():
    errors = validate()
    if errors:
        raise SystemExit(str(errors))
    reached = coverage()
    rows = list(report(programs(), reached))
    print("# 程序入口与执行行复核\n")
    print(
        "运行 `python -B -m verification.branches`，先核对结构索引和写入边界，再用 Python 3.12 的 sys.monitoring 执行全部单元测试。统计函数内的赋值、调用表达式、条件入口、循环、匹配、跳转与返回行。类声明、导入、类型标注、文档串和显式抛错不计。\n"
    )
    print("|模块|检查行|未执行|\n|---|---:|---:|")
    for module, n, missing in rows:
        print(f"|{module}|{n}|{len(missing)}|")
    gaps = [(m, line, expr) for m, _, missing in rows for line, expr in missing]
    if gaps:
        raise SystemExit(str(gaps))
    print(
        f"\n共 {sum(n for m, n, _ in rows)} 个执行行。命中条件所在行不能单独证明条件两侧正确。分支依据另见[结构审计与保持性](forward-proof.md)，测试区分局部构造与合法前缀。"
    )


if __name__ == "__main__":
    main()
