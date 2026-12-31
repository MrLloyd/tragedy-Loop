"""只用已验收正向程序和原有逐规则样例，重取合法标签、授权观察和旧断言。"""
from hashlib import sha256
import json
from pathlib import Path
from subprocess import Popen, PIPE
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import rule_cases as cases


def produce(oracle):
    exe = Path(oracle).resolve(strict=True)
    expected = "931c8fd1c8f11c7343ee024d41d5c6e35feb13c9b4d17411b91776fe335bf5fe"
    if sha256(exe.read_bytes()).hexdigest() != expected or not __debug__:
        raise RuntimeError("须使用已锁正向程序并保留断言")
    groups = [cases.casting, cases.appearance, cases.doctor, cases.reuse, cases.movement,
              cases.zero, cases.events, cases.declarations, cases.letters, cases.locks]
    plans = []
    with Popen([exe], stdin=PIPE, stdout=PIPE, encoding="utf8") as oracle:
        cases.forward = oracle
        for group in groups:
            for trial in group():
                plans.append(trial.job())
    if len(plans) != 27 or sum(len(p["checks"]) for p in plans) != 55:
        raise RuntimeError("原始样例数量不符")
    return ("\n".join(json.dumps(p,ensure_ascii=False,separators=(",",":")) for p in plans)+"\n").encode("utf8")


if __name__ == "__main__":
    data = produce(sys.argv[1])
    (HERE / "BoundedInputs.jsonl").write_bytes(data)
    print(sha256(data).hexdigest(), len(data))
