"""行共享构建的交错复验。沿用原采样、超时、读数验证和比较方法。"""
import argparse
import datetime as dt
import hashlib
import itertools
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
BENCH = HERE.parent / "bucket-bench"
if hashlib.sha256((BENCH / "three.py").read_bytes()).hexdigest() != (
        "91967a7f909390d8b259b25282fdbb012db4711bf4213fd42e8ab40954248872"):
    raise ValueError("交错采样脚本变化")
sys.path.insert(0, str(BENCH))
import three

# 本验收进程独立绑定三个程序、顺序和唯一源文件差量。保留旧版的全部核查。
BUCKET = "8edf66f5b7131a7595deb9fecb9d89b143eb376ecbfaf76179f8aafde56997f7"
CANDIDATE = "c8def8d5b8defac6180a5eefdc5bb33ca1629d263e091f6724bf5586f7720f23"
STEP = "20528eb481449981d671651847f0881271998fd89b30712e39028536c2d899d4"
three.check(three.DIGEST["bucket"] == BUCKET, "对照摘要")
three.NAMES = ("base", "bucket", "suffix")
three.DIGEST = dict(base=three.b.SOLVER, bucket=BUCKET, suffix=CANDIDATE)
three.ORDER = tuple(itertools.permutations(three.NAMES))
three.SOURCE = {**three.CHANGES, "Protagonist/StepReuse.lean": STEP}
reference_provenance = three.provenance


def provenance():
    manifest = reference_provenance()
    path = Path(__file__).resolve()
    manifest["scripts"][path.relative_to(three.b.HERE).as_posix()] = three.sha(path.read_bytes())
    return manifest


if __name__ == "__main__":
    three.provenance = provenance
    parser = argparse.ArgumentParser()
    parser.add_argument("--out", type=Path, default=HERE / "paired")
    parser.add_argument("--sample", nargs=2, type=Path, metavar=("BASE", "BUCKET"))
    parser.add_argument("--stop", type=Path)
    parser.add_argument("--until", type=dt.datetime.fromisoformat)
    args = parser.parse_args()
    if args.sample:
        three.collect(args)
    three.report(args.out)
