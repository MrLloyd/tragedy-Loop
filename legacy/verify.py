"""在一次性目录内运行旧回归，正式 UI 不导入这个模块。"""
from pathlib import Path
from tempfile import TemporaryDirectory
from zipfile import ZipFile
import argparse
import hashlib
import os
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
BASE = Path("lean/audit/algebra/baseline/locked.zip")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("check",choices=["tests","independent","structure","branches","replay","scenarios","benchmark"])
    parser.add_argument("cases",nargs="*",type=int)
    args = parser.parse_args()
    if hashlib.sha256((ROOT/BASE).read_bytes()).hexdigest()!="f3079db2d451e45982c00d8cb4a016937d222246587c29ce0e1b802efee63efc":
        raise RuntimeError("冻结包不符")
    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        with ZipFile(ROOT/BASE) as z:
            for n in z.namelist():
                if n.startswith("forward/"):
                    z.extract(n,work)
        env = dict(os.environ,PYTHONPATH=tmp)
        cmd = [sys.executable,"-B","-X","utf8"]
        if args.check=="independent":
            cmd += ["audit/algebra/independent.py",*map(str,args.cases)]
            cwd = ROOT/"lean"
        else:
            with ZipFile(ROOT/"legacy/regression.zip") as z:
                z.extractall(work)
            for folder in ("verification","docs/math"):
                shutil.copytree(ROOT/folder,work/folder)
            (work/BASE).parent.mkdir(parents=True)
            shutil.copyfile(ROOT/BASE,work/BASE)
            cmd += ["-m","unittest","discover","-q"] if args.check=="tests" else ["-m","verification."+args.check]
            cwd = work
        return subprocess.run(cmd,cwd=cwd,env=env).returncode


if __name__=="__main__":
    sys.exit(main())
