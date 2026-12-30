"""复验提示、结构页、追加后的完整页在同一原串上共享进度。在 lean 目录运行。"""
from pathlib import Path
import hashlib
import json
import os
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
build = Path(".lake/build")
env = dict(os.environ, LEAN_PATH=str((build / "lib/lean").resolve()))

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def main():
    if not __debug__:
        raise RuntimeError("验收须开启断言")
    native = build / "bin/protagonist.exe"
    inputs = [native, native.with_suffix(".exe.rsp"), HERE / "Depth.lean", Path(__file__),
              HERE.parent / "fixtures/same.json"]
    locked = {p.name: sha(p) for p in inputs}
    lines = inputs[1].read_text("utf8").splitlines()
    assert "Main.c.o" in lines[0]
    with tempfile.TemporaryDirectory(dir=build) as wd:
        d = Path(wd)
        (d / "link.rsp").write_text("\n".join(lines[1:]), encoding="utf8")
        subprocess.run(["lean", "-c", d / "audit.c", inputs[2]], check=True, env=env)
        subprocess.run(["leanc", "-O2", "-c", "-o", d / "audit.o", d / "audit.c"], check=True)
        subprocess.run(["leanc", "-o", d / "audit.exe", d / "audit.o", "@" + str(d / "link.rsp")],
                       check=True)
        result = subprocess.check_output([d / "audit.exe"]).decode("utf8").strip()
    assert not d.exists() and all(locked[p.name] == sha(p) for p in inputs)
    print(result)
    (HERE / "depth.json").write_text(json.dumps({"文件": locked, "结果": result},
                                              ensure_ascii=False, indent=2) + "\n",
                                    encoding="utf8", newline="\n")

if __name__ == "__main__":
    main()
