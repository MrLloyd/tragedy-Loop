"""检查本地联合求解器的发布标记和程序摘要。观察只交给 Lean 进程。"""
import hashlib
import json
from pathlib import Path
import subprocess
import sys


def run(root):
    exe = root / ".lake/build/bin/protagonist.exe"
    receipt = root / "audit/joint/release.json"
    try:
        record = json.loads(receipt.read_bytes())
        if record["启用"] is not True:
            raise ValueError("发布已停用")
        with exe.open("rb") as stream:
            digest = hashlib.file_digest(stream, "sha256").hexdigest()
        if digest != record["protagonist.exe"]:
            raise ValueError("入口摘要不符")
        status = subprocess.run([exe]).returncode
        if status:
            raise ValueError(f"程序异常退出 {status}")
        return 0
    except (OSError, ValueError, KeyError, TypeError) as error:
        print(f"联合求解已停用。{error}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    sys.exit(run(Path(__file__).resolve().parents[1]))
