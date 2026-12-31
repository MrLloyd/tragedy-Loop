"""只读 Lake 生成的正式对象，在临时目录中改换验收入口，输出独立复算记录。"""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
from pathlib import Path
from subprocess import PIPE, run
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
LEAN = HERE.parents[2]
BUILD = LEAN / ".lake/build"
ENTRY = HERE / "BoundedHistory.lean"
SHARDS = [["AHR"], ["HSA", "WM"], ["MC", "MZ"], ["placement", "FS", "BTX", "BTX+", "LL"]]


def snapshot(lines):
    files = [ENTRY, Path(__file__).resolve(), LEAN / "tests/configs.json",
             HERE.parent / "fixtures/same.json", BUILD / "bin/protagonist.exe"]
    objects = [LEAN / json.loads(line) for line in lines[1:] if line.endswith(b'.c.o.noexport"')]
    if not any(obj.name == "Protocol.c.o.noexport" and obj.parent.name == "Protagonist"
               for obj in objects):
        raise ValueError("联合入口缺失")
    hashes = {p.relative_to(LEAN).as_posix(): sha256(p.read_bytes()).hexdigest() for p in files}
    objects_hash = sha256()
    for obj in objects:
        objects_hash.update(obj.relative_to(LEAN).as_posix().encode("utf8"))
        objects_hash.update(sha256(obj.read_bytes()).digest())
    return {"sha256": hashes, "链接对象数": len(objects), "对象联合摘要": objects_hash.hexdigest()}


def main():
    link = BUILD / "bin/protagonist.exe.rsp"
    lines = link.read_bytes().splitlines()
    if b"Protagonist" not in lines[0] or b"Main.c.o" not in lines[0]:
        raise ValueError("正式入口链接布局已变")
    before = snapshot(lines)
    with TemporaryDirectory(prefix="Bounded", dir=HERE) as tmp:
        rsp = Path(tmp) / "audit.rsp"
        rsp.write_bytes(b"\n".join(lines[1:]) + b"\n")
        src = Path(tmp) / "audit.c"
        exe = Path(tmp) / "audit.exe"
        run(["lake", "-f", "protagonist.toml", "env", "lean", "-c", src, ENTRY],
            cwd=LEAN, check=True)
        run(["leanc", "-O1", "-o", exe, src, "@" + str(rsp)], cwd=LEAN, check=True)

        def verify(args):
            result = run([exe, *args], cwd=LEAN, check=True, stdout=PIPE, encoding="utf8")
            return result.stdout.splitlines()

        with ThreadPoolExecutor(max_workers=len(SHARDS)) as pool:
            reports = [line for group in pool.map(verify, SHARDS) for line in group]
    if len(reports) != 45 or len(set(reports)) != 45:
        raise ValueError("九配置四权限或三次放置的九项差分不完整")
    if link.read_bytes().splitlines() != lines or snapshot(lines) != before:
        raise RuntimeError("复算期间对象或输入改变，须从同一版重测")
    print(json.dumps({
        **before,
        "每组三项": ["原史数", "停点数", "各已达父节点的未访行数之和"],
        "复算记录": reports
    }, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
