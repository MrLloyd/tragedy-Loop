"""隔离构建联合求解入口及正式正向复算程序。禁止导入工作区库、缓存或旧实现。"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import shutil
import subprocess
import tempfile
import tomllib
from pathlib import Path


HERE = Path(__file__).resolve().parent
LEAN = HERE.parents[1]
TOOLS = (LEAN.parent / ".tools/lean-4.19.0-windows/bin").resolve()
BASE = ("Calculus", "Space", "Finite", "Rules")
LIBS = (*BASE, "Protagonist")
RELEASE = LEAN / "audit/algebra/release.json"


def sha(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def run(dir_, env, *args):
    proc = subprocess.run(args, cwd=dir_, env=env, encoding="utf8", errors="replace",
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if proc.returncode:
        raise RuntimeError(f"{args}\n{proc.stdout[-5000:]}")
    return proc.stdout.strip()


def check_source(candidate=False):
    release = json.loads(RELEASE.read_bytes())
    if candidate:
        # 仅用于未发布源码的独立对照。不能给 release.py 提供启用依据。
        locked = json.loads((HERE / "history-dependency.json").read_bytes())
        assert locked["基准"] == sha(RELEASE)
        assert set(locked["源码差异"]) <= release["源码"].keys()
        release["源码"].update(locked["源码差异"])
        release["程序"]["forward"] = locked["正向"]
    baseline = {p: sha(LEAN / p) for p in release["源码"]}
    for name, digest in baseline.items():
        assert digest == release["源码"][name], f"正向文件异版 {name}"
    forwarded = {p.relative_to(LEAN).as_posix() for d in BASE for p in (LEAN / d).rglob("*.lean")}
    assert forwarded == {name for name in baseline if name.split("/")[0] in BASE}
    package = tomllib.loads((LEAN / "protagonist.toml").read_text("utf8"))
    assert not package.get("require")
    assert {lib["name"] for lib in package["lean_lib"]} == set(LIBS)
    assert package["defaultTargets"] == ["protagonist"]
    assert [(exe["name"], exe["root"]) for exe in package["lean_exe"]
            if exe["name"] == "protagonist"] == [("protagonist", "Protagonist.Main")]
    return release


def stage(src, work):
    assert src.is_file() and not src.is_symlink()
    name = src.relative_to(LEAN)
    dst = work / name
    assert dst.resolve().is_relative_to(work) and not dst.exists()
    dst.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(src, dst)
    return name.as_posix(), sha(dst)


def environment(work):
    system = Path(os.environ["SystemRoot"])
    env = {k: os.environ[k] for k in ("SystemRoot", "WINDIR", "COMSPEC", "PATHEXT")
           if k in os.environ}
    env["PATH"] = os.pathsep.join(map(str, (TOOLS, system / "System32", system)))
    for k in ("HOME", "USERPROFILE", "TEMP", "TMP"):
        env[k] = str(work)
    return env


def isolation(work, env, release, oracle_only):
    assert not tuple(work.iterdir())
    lean = run(work, env, TOOLS / "lean.exe", "--version")
    assert lean == release["编译器"], lean
    inputs = [LEAN / "lean-toolchain", LEAN / "protagonist.toml"]
    for lib in (BASE if oracle_only else LIBS):
        inputs.extend(sorted((LEAN / lib).rglob("*.lean")))
    copied = dict(stage(src, work) for src in inputs)
    assert not (work / ".lake").exists()
    assert set(p.relative_to(work).as_posix() for p in work.rglob("*") if p.is_file()) == set(copied)
    lake = TOOLS / "lake.exe"
    bins = work / ".lake/build/bin"
    record = {"编译器": lean, "正向发布清单": sha(RELEASE), "正向核对文件数": len(release["源码"])}
    if not oracle_only:
        print("在空目录构建 protagonist，复制源文件", len(copied), flush=True)
        log = run(work, env, lake, "-f", "protagonist.toml", "build", "protagonist")
        assert "uses 'sorry'" not in log and "error:" not in log, log[-2000:]
        assert {p.name for p in bins.glob("*.exe")} == {"protagonist.exe"}
        native = bins / "protagonist.exe"
        manifest = json.loads((work / "lake-manifest.json").read_bytes())
        assert not manifest["packages"]
        objects = work / ".lake/build/lib/lean"
        deps = sorted(p.relative_to(objects).with_suffix(".lean").as_posix()
                      for p in objects.rglob("*.olean"))
        assert "Protagonist/Main.lean" in deps and "Rules/Round.lean" in deps
        assert all(name in copied for name in deps)
        record["联合入口"] = sha(native)
        record["联合源码"] = {k: v for k, v in copied.items() if k not in release["源码"]}
        record["实际构建模块"] = deps
        print("已构建联合入口", record["联合入口"], len(deps), "个模块", flush=True)
    # 此时联合入口已经独立完成。随后才放入正向 main，单独编译测试用的复算器。
    stage(LEAN / "AlgebraMain.lean", work)
    libraries = "".join(f'\n[[lean_lib]]\nname = "{lib}"\n' for lib in BASE)
    (work / "oracle.toml").write_text(
        'name = "protagonist"\nversion = "0.1.0"\n' + libraries +
        '\n[[lean_exe]]\nname = "forward"\nroot = "AlgebraMain"\n'
        'moreLinkArgs = ["-Wl,--no-insert-timestamp"]\n', encoding="utf8")
    run(work, env, lake, "-f", "oracle.toml", "build", "forward")
    oracle = bins / "forward.exe"
    record["正向程序"] = sha(oracle)
    print("正向程序", record["正向程序"], flush=True)
    assert record["正向程序"] == release["程序"]["forward"], "正向程序与封存不一致"
    if not oracle_only:
        from protocol import verify
        record["协议"] = verify(native, oracle, cwd=work, env=env)
        audit_only = [HERE / "FailureCheck.lean", HERE / "fixtures/same.json"]
        record["故障测试输入"] = dict(stage(src, work) for src in audit_only)
        # Lean 4.19 解释器无法加载依赖类型 match 的私有 splitter。
        # 正式入口及其依赖清单固定后，才另编译同一份故障验收。
        (work / "failure.toml").write_text(
            (work / "protagonist.toml").read_text("utf8") +
            '\n[[lean_exe]]\nname = "failureCheck"\nroot = "audit.joint.FailureCheck"\n',
            encoding="utf8")
        run(work, env, lake, "-f", "failure.toml", "build", "failureCheck")
        result = run(work, env, bins / "failureCheck.exe")
        assert sha(native) == record["联合入口"]
        assert result.endswith("故障前后会话、游标及后续输出一致"), result
        record["故障测试"] = result.splitlines()[-1]
        print(record["故障测试"], flush=True)
    for name, digest in copied.items():
        assert sha(LEAN / name) == digest, f"复验过程中源码已变动 {name}"
    return record


def main():
    if not __debug__:
        raise RuntimeError("验收必须开启断言")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--oracle-only", action="store_true", help="只检查隔离正向复建，不计联合验收")
    parser.add_argument("--record", action="store_true", help="全部通过后保存本次记录")
    parser.add_argument("--candidate", action="store_true", help="仅核对本轮源码，结果不进入发布清单")
    args = parser.parse_args()
    if args.record and args.oracle_only:
        parser.error("部分检查不得写入联合验收记录")
    release = check_source(args.candidate)
    temp_root = Path(tempfile.gettempdir()).resolve()
    with tempfile.TemporaryDirectory(prefix="joint-check-", dir=temp_root) as tmp:
        work = Path(tmp).resolve()
        assert work.parent == temp_root and work.name.startswith("joint-check-")
        record = isolation(work, environment(work), release, args.oracle_only)
    assert not work.exists()
    if args.record:
        record["检查脚本"] = {n: sha(HERE / n) for n in ("clean.py", "protocol.py")}
        if args.candidate:
            record["仅候选验收"] = sha(HERE / "history-dependency.json")
        (HERE / ("history-clean.json" if args.candidate else "clean.json")).write_text(json.dumps(record, ensure_ascii=False, indent=2) + "\n",
                                         encoding="utf8", newline="\n")
    print("隔离检查通过，临时目录已清理", flush=True)


if __name__ == "__main__":
    main()
