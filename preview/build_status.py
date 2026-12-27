"""Run with Lean 4.19 on PATH after lake build forward. Only link the read-only UI query."""
from pathlib import Path
import subprocess

lean = Path(__file__).resolve().parents[1]/"lean"
build = lean/".lake/build"


def run(*cmd):
    subprocess.run(cmd, cwd=lean, check=True)


if __name__=="__main__":
    links = (build/"bin/forward.exe.rsp").read_text(encoding="utf8").splitlines()
    if "AlgebraMain.c.o.noexport" not in links[0]:
        raise RuntimeError("请先构建正式入口并核对 Lake 链接格式")
    run("lake","env","lean","-R","../preview","-c",".lake/build/ir/status.c","../preview/status.lean")
    run("lake","env","leanc","-O3","-c",".lake/build/ir/status.c","-o",".lake/build/ir/status.o")
    rsp = build/"bin/status.exe.rsp"
    rsp.write_text("\n".join(links[1:]),encoding="utf8")
    prefix = Path(subprocess.check_output(["lean","--print-prefix"],cwd=lean,text=True,encoding="utf8").strip())
    run(prefix/"bin/clang.exe","-o",".lake/build/bin/status.exe",".lake/build/ir/status.o","@.lake/build/bin/status.exe.rsp")
