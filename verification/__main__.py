"""检查正式基线是否发生漂移。"""

import hashlib
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
MATH = ROOT / "docs/math"
LOCK = Path(__file__).with_name("math-lock.json")


def versions():
    return {
        path.relative_to(MATH).as_posix(): hashlib.sha256(path.read_bytes()).hexdigest()
        for path in sorted(MATH.rglob("*.md"))
    }


def drift(expected, actual):
    return sorted(k for k in expected.keys() | actual.keys() if expected.get(k) != actual.get(k))


def main():
    expected = json.loads(LOCK.read_text("utf8"))
    errors = drift(expected, versions())
    if errors:
        print("数学基线差异", errors, file=sys.stderr)
        return 1
    print(f"数学基线一致，{len(expected)} 个文件")
    return 0


if __name__ == "__main__":
    sys.exit(main())
