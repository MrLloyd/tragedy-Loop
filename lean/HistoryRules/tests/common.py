"""运行独立 Lean 入口。对照程序仅在测试使用。"""
import json
import subprocess
from contextlib import contextmanager
from pathlib import Path

HERE = Path(__file__).resolve().parent
LEAN = HERE.parents[1]
ORIGINAL = LEAN / ".lake/build/bin"
BIN = LEAN.parent / ".tools/history-rules/.lake/build/bin"


@contextmanager
def session(name):
    exe = (ORIGINAL if name in ("solver", "forward") else BIN) / (name + ".exe")
    with subprocess.Popen([exe], encoding="utf-8", stdin=subprocess.PIPE,
                          stdout=subprocess.PIPE) as proc:
        def request(op, **args):
            proc.stdin.write(json.dumps(dict(op=op, **args), ensure_ascii=False) + "\n")
            proc.stdin.flush()
            line = proc.stdout.readline()
            if not line:
                raise RuntimeError((name, op, proc.poll()))
            return json.loads(line)
        try:
            yield request
        finally:
            proc.stdin.close()


def load(bench, candidates, a="0"):
    def part(case):
        cut = case["cut"]
        return dict(config=case["config"], labels=case["labels"][:cut],
                    budget=case.get("budget", len(case["labels"]) - cut))
    result = bench("load", entries=[part(c) for c in candidates], audience=a)
    assert result == len(candidates), (candidates[0]["name"], result)


def view(forward, case, a="0", length=None):
    i = forward("initialize", config=case["config"])["ok"]["id"]
    t = forward("replay", id=i, labels=case["labels"][:length])["ok"]["id"]

    def seat(k):
        return forward("observe", id=t, seat=k)["ok"]
    return [seat(k) for k in "012"] if a == "team" else seat(a)


def keys(result):
    assert result.get("complete") is False, result
    assert len(result["configs"]) == len(result["keys"]) == len(set(result["keys"]))
    return frozenset(result["keys"])


def compare(bench, target, n=None):
    ref = bench("original", history=target)
    opt = bench("optimized", history=target)
    assert keys(ref) == keys(opt)
    if n is not None:
        assert len(keys(ref)) == n, (n, len(keys(ref)), opt["stats"])
    return opt["stats"]
