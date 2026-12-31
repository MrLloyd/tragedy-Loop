"""额外有界验收。临时将原有验收文件的辅助声明与新测试入口一起编译。"""
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run
import sys
from BoundedRun import BUILD, HERE, LEAN, snapshot


def compile_case(tmp, link, name, utility, entry):
    source = (HERE / f"{name}.lean").read_text(encoding="utf8")
    helper = (HERE / f"{utility}.lean").read_text(encoding="utf8")
    head, main, _ = helper.partition("\ndef main ")
    if not main:
        raise ValueError("缺验收主函数")
    files = [head, source]
    if name == "BoundedChoices":
        files.insert(1, (HERE / "BoundedRules.lean").read_text(encoding="utf8"))
    imports, body = [], []
    for file in files:
        for row in file.splitlines():
            if row.startswith("import "):
                if not row.startswith("import audit."):
                    imports.append(row)
            else:
                body.append(row)
    shared = tmp / f"{name}.lean"
    body.append(f"def main : IO Unit := Audit.{name}.{entry}")
    shared.write_text("\n".join(dict.fromkeys(imports))+"\n"+"\n".join(body)+"\n", encoding="utf8")
    src, exe = shared.with_suffix(".c"), shared.with_suffix(".exe")
    run(["lake","-f","protagonist.toml","env","lean","-c",src,shared], cwd=LEAN,check=True)
    run(["leanc","-O1","-o",exe,src,"@"+str(link)], cwd=LEAN,check=True)
    run([exe], cwd=LEAN,check=True)


def main():
    params = BUILD / "bin/protagonist.exe.rsp"
    lines = params.read_bytes().splitlines()
    if b"Protagonist" not in lines[0] or b"Main.c.o" not in lines[0]:
        raise ValueError("正式入口链接布局已变")
    before = snapshot(lines)
    cases = [("BoundedAbility", "ActionMatrix", "matrix"), ("BoundedChoices", "BoundedHistory", "runAll"),
             ("BoundedEarly","ActionMatrix","verify")]
    if "BoundedRules" in sys.argv[1:]:
        from hashlib import sha256
        data = (HERE / "BoundedInputs.jsonl").read_bytes()
        if sha256(data).hexdigest() != "73f3b4f95610a2cede299f32113e888ebb80c819a0981ca052774bc807918553":
            raise RuntimeError("逐规则原始夹具变化")
        cases.append(("BoundedRules","BoundedHistory","verify"))
    with TemporaryDirectory(dir=HERE, prefix="Bounded") as folder:
        tmp = Path(folder)
        rsp = tmp / "link.rsp"
        rsp.write_bytes(b"\n".join(lines[1:]) + b"\n")
        for name, utility, entry in cases:
            if not sys.argv[1:] or name in sys.argv[1:]:
                compile_case(tmp, rsp, name, utility, entry)
    if params.read_bytes().splitlines() != lines or snapshot(lines) != before:
        raise ValueError("验收期间正式对象或输入已变")
    print(before["对象联合摘要"])


if __name__ == "__main__":
    main()
