"""复用实装对象检验牌、行动和 FS 多轮见证。"""
from pathlib import Path
import json
import sys
from subprocess import run
from tempfile import TemporaryDirectory
from BoundedRun import HERE, BUILD, LEAN, snapshot, sha256


def check(dest, name):
    source = HERE / (name+".lean")
    link = BUILD/"bin/protagonist.exe.rsp"
    lines = link.read_bytes().splitlines()
    if b"Main.c.o" not in lines[0]:
        raise ValueError("入口不符")
    files = [Path(__file__), source, *sorted(HERE.parent.glob("choice-*.jsonl")),
             *sorted((HERE.parent/"fixtures").glob("*.json"))]
    extra = []
    if name == "PlotReplay":
        extra = [BUILD/"ir/Protagonist/PlotProof.c"]
        files += [*extra, LEAN/"Protagonist/PlotProof.lean"]

    def proof():
        return {**snapshot(lines), "输入": {p.relative_to(LEAN).as_posix():
                sha256(p.read_bytes()).hexdigest() for p in files}}

    start = proof()
    with TemporaryDirectory(dir=HERE, prefix="CheckActions") as folder:
        tmp = Path(folder)
        rsp = tmp/"test.rsp"
        rsp.write_bytes(b"\n".join(lines[1:])+b"\n")
        src, exe = tmp/"test.c", tmp/"test.exe"
        run(["lake","-f","protagonist.toml","env","lean","-c",src,source],cwd=LEAN,check=True)
        run(["leanc","-O1","-o",exe,src,*extra,"@"+str(rsp)],cwd=LEAN,check=True)
        rows = run([exe],cwd=LEAN,check=True,stdout=-1,encoding="utf8").stdout.splitlines()
    if not rows or proof()!=start or link.read_bytes().splitlines()!=lines:
        raise ValueError(name)
    with (dest/(name+".json")).open("x",encoding="utf8",newline="\n") as output:
        json.dump({**start,"核验":rows},output,ensure_ascii=False,indent=2)
        output.write("\n")
    print(name,len(rows),flush=True)


if __name__=="__main__":
    folder = Path(sys.argv[1])
    folder.mkdir(exist_ok=True)
    for name in ("PlotReplay","ActionReplay","ActionDeck"):
        if len(sys.argv)==2 or name in sys.argv[2:]:
            check(folder,name)
