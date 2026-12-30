"""调用原有的跨版本协议、耗时和启动器验收。只在测试侧测量峰值。"""
import json
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import history_cost
from clean import LEAN, sha

def main():
    if not __debug__:
        raise RuntimeError("验收必须开启断言")
    r = history_cost.measure()
    print("峰值字节", r["峰值字节"], [len(x["keys"]) for x in r["逐次"]], flush=True)
    for test in ("continuationCases", "history_protocol", "test_launcher_time"):
        cmd = ([str(LEAN / ".lake/build/bin/continuationCases.exe")] if test == "continuationCases"
               else [sys.executable, "-B", "-X", "utf8", str(HERE.parent / (test + ".py"))])
        p = subprocess.run(cmd, cwd=LEAN, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                           encoding="utf8")
        print(test, p.stdout, flush=True)
        p.check_returncode()
        r[test] = p.stdout.splitlines()
    assert r["程序"] == sha(LEAN / ".lake/build/bin/protagonist.exe")
    r["检查文件"] = {n: sha(HERE.parent / n) for n in
                    ("history_protocol.py", "history_cost.py", "Continuation.lean",
                     "test_launcher_time.py", "example.jsonl", "frontier/sessions.py")}
    (HERE / "protocol.json").write_text(json.dumps(r, ensure_ascii=False, indent=2) + "\n",
                                       encoding="utf8", newline="\n")

if __name__ == "__main__":
    main()
