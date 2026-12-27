"""旧输入路径对照只允许冻结的程序。禁止切换后拿当前程序与自身比。"""
from hashlib import sha256
import json
from pathlib import Path

def legacy():
    expected = json.loads(Path("audit/algebra/baseline/version.json").read_bytes())["程序SHA256"]
    for name in ("legacyForward","forward"):
        exe = Path(".lake/build/bin",name+".exe").resolve()
        if exe.is_file() and sha256(exe.read_bytes()).hexdigest()==expected:
            return exe
    raise RuntimeError("需要封存对照程序。请按验收说明在隔离目录构建旧版，再复制其 forward.exe 为 .lake/build/bin/legacyForward.exe")

