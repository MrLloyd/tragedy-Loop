"""覆盖和行为比较与引擎实现解耦。"""

from dataclasses import dataclass
from itertools import zip_longest
from typing import Mapping

from .catalog import RULINGS, references


@dataclass(frozen=True)
class Evidence:
    symbol: str
    tests: tuple[str, ...]
    binding: str | None = None
    requires: tuple[str, ...] = ()


def audit(expected: set[str], actual: Mapping[str, Evidence], symbols, cases):
    refs = references()
    errors = {}
    for key in expected | actual.keys():
        if key not in expected:
            errors[key] = "多余"
        elif key not in actual:
            errors[key] = "缺项"
        else:
            entry = actual[key]
            if entry.symbol not in symbols:
                errors[key] = "程序符号缺失"
            elif not entry.tests or not set(entry.tests) <= cases:
                errors[key] = "验证缺失"
            elif refs.get(key) != entry.binding:
                errors[key] = "共式错绑"
    # 缺少裁定会影响其消费者。缺少被引分句则沿实际调用关系反查。
    while True:
        size = len(errors)
        for src, targets in RULINGS.items():
            if src in errors:
                for dst in targets:
                    if dst in expected:
                        errors.setdefault(dst, "受影响 " + src)
        for key, entry in actual.items():
            dependencies = entry.requires + ((entry.binding,) if entry.binding else ())
            for dep in dependencies:
                if dep not in actual or dep in errors:
                    errors.setdefault(key, "依赖缺失 " + dep)
        if size == len(errors):
            return dict(sorted(errors.items()))


@dataclass(frozen=True)
class Difference:
    path: str
    step: int
    formula: str
    field: str
    expected: object
    actual: object


def compare(path, expected, actual):
    """输入为独立生成的逐步记录。0 表示初态。"""
    missing = object()
    for i, (left, right) in enumerate(zip_longest(expected, actual, fillvalue=missing)):
        if left is missing or right is missing:
            return Difference(path, i, "-", "步骤", left is not missing, right is not missing)
        for key in sorted(left.keys() | right.keys()):
            if left.get(key, missing) != right.get(key, missing):
                return Difference(
                    path, i, left["式号"], key, left.get(key, "缺项"), right.get(key, "缺项")
                )
    return None
