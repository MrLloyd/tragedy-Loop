"""每桌一个正式引擎进程。句柄只在进程内有效。"""
import hashlib
import json
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[1]
EXE = ROOT / "lean/.lake/build/bin/forward.exe"
LOCK = ROOT / "lean/audit/algebra/release.json"


class Engine:
    def __init__(self):
        if not EXE.is_file():
            raise RuntimeError("缺少正式引擎。请使用完整发布包或在 lean 目录执行 lake build。")
        with EXE.open("rb") as f:
            digest = hashlib.file_digest(f, "sha256").hexdigest()
        if digest != json.loads(LOCK.read_bytes())["程序"]["forward"]:
            raise RuntimeError("引擎与正式验收版本不一致，请检查安装目录。")
        self.reader = None
        self.proc = self.spawn(EXE)

    @staticmethod
    def spawn(exe):
        return subprocess.Popen([exe], cwd=EXE.parent, stdin=subprocess.PIPE,
                                     stdout=subprocess.PIPE, encoding="utf8",
                                     creationflags=getattr(subprocess, "CREATE_NO_WINDOW", 0))

    def call(self, op, **args):
        return self.exchange(self.proc,dict(op=op, **args))

    def project(self, now, people):
        if self.reader is None:
            self.reader = self.spawn(EXE.with_name("status.exe"))
        return self.exchange(self.reader, dict(now=now,people=people))

    @staticmethod
    def exchange(p, data):
        if p.poll() is None:
            p.stdin.write(json.dumps(data, ensure_ascii=False,allow_nan=False)+"\n")
            p.stdin.flush()
            line = p.stdout.readline()
            if line:
                reply = json.loads(line)
                if "error" in reply:
                    raise ValueError(reply["error"])
                return reply["ok"]
        raise RuntimeError("正式引擎已退出，请重新开局。")

    def close(self):
        for p in (self.proc, self.reader):
            if p is None:
                continue
            if p.poll() is None:
                p.terminate()
            p.wait()
            p.stdin.close()
            p.stdout.close()

