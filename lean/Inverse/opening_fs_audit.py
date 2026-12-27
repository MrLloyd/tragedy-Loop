"""全页核对 FS 小盘。只用于独立复验，不被求解器导入。"""
from concurrent.futures import ThreadPoolExecutor
from itertools import permutations
from subprocess import Popen, PIPE
from argparse import ArgumentParser

from incremental_test import ROOT, fixture
from regression import ask


def launch(name):
    return Popen([ROOT / ".lake/build/bin" / f"{name}.exe"],
                 stdin=PIPE, stdout=PIPE, encoding="utf8")


def sample():
    fs, labels = fixture("FS")
    path = labels[:4]
    path[2]["pick"]["arg"]["vote"]["giveUp"] = False
    with launch("forward") as f:
        i = ask(f, op="initialize", config=fs)["ok"]["id"]
        j = ask(f, op="replay", id=i, labels=path)["ok"]["id"]
        return ask(f, op="observe", id=j, seat="0")["ok"]


def reference():
    primary = {"FS.R1": ["主谋"], "FS.R2": ["关键人物", "邪教徒"],
               "FS.R3": ["关键人物", "杀手", "主谋"]}
    secondary = [("FS.R4", ["传谣人", "杀人狂"]), ("FS.R6", ["传谣人"])]
    secondary += [("FS.R5", ["传谣人", "亲友"] + ["暴徒"] * b) for b in range(3)]
    for hidden in ([], ["转校生"], ["神灵"], ["神灵", "转校生"]):
        names = sorted(["医生", "职员", "男学生", "女学生"] + hidden)
        for y, main in primary.items():
            for x, side in secondary:
                slots = main + side
                for holders in permutations(names, len(slots)):
                    if slots[-2:] == ["暴徒", "暴徒"] and holders[-2] > holders[-1]:
                        continue
                    roles = dict.fromkeys(names, "平民")
                    roles.update(zip(holders, slots))
                    for actor in names:
                        yield y, x, tuple(roles.items()), actor


def signature(c):
    assert "title" not in c and len(c["calendar"]) == len(c["x"]) == 1
    event = c["calendar"][0]
    assert "secret" not in event and event["event"] == "FS.E5"
    roles = {r["name"]: r["role"]["front"] for r in c["roster"]}
    assert len(roles) == len(c["roster"])
    extra = {}
    if "神灵" in roles:
        extra["loop"] = 2
    if "转校生" in roles:
        extra["day"] = 1
    if c["x"][0] == "FS.R5":
        extra["b"] = list(roles.values()).count("暴徒")
    assert c["extra"] == extra
    return c["y"], c["x"][0], tuple(sorted(roles.items())), event["actor"]


def run(workers):
    h = sample()
    expected = set(reference())
    total = len(expected)
    assert total == 44300
    width = 100

    def shard(worker):
        answers = []
        with launch("solver") as s:
            for start in range(worker * width, total, workers * width):
                result = ask(s, op="opening", audience="0", history=h, offset=start, limit=width)
                assert result["total"] == total and result["complete"] is False
                assert result["next"] == (start + width if start + width < total else None)
                assert len(result["keys"]) == len(result["configs"]) == width
                answers.extend((k, signature(c)) for k, c in zip(result["keys"], result["configs"]))
        return answers

    keys = set()
    with ThreadPoolExecutor(max_workers=workers) as pool:
        for batch in pool.map(shard, range(workers)):
            for key, sig in batch:
                expected.remove(sig)
                keys.add(key)
    assert not expected and len(keys) == total
    print(f"FS 共 {total // width} 页，{total} 个不同族键，独立逐项比对无遗漏或重复")


if __name__ == "__main__":
    options = ArgumentParser()
    options.add_argument("--workers", type=int, default=1)
    run(options.parse_args().workers)
