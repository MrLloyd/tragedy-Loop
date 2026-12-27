"""只验证锁定输入。不导入规则或预期。"""
import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
LOCK = Path(__file__).with_name("sources.json")


def verify():
    expected = json.loads(LOCK.read_text(encoding="utf8"))
    paths = {f"docs/math/{p.relative_to(ROOT / 'docs/math').as_posix()}"
             for p in (ROOT / "docs/math").rglob("*.md")}
    paths.update(expected)
    differences = []
    for path in sorted(paths):
        src = ROOT / path
        actual = hashlib.sha256(src.read_bytes()).hexdigest() if src.is_file() else None
        if actual != expected.get(path):
            differences.append((path, expected.get(path), actual))
    if differences:
        raise SystemExit("来源差异（路径、预期、实际）\n" + "\n".join(map(str, differences)))
    print(f"来源一致，共 {len(paths)} 份")


if __name__ == "__main__":
    verify()
