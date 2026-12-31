"""同一批和两批的区域门槛，各取真实原前缀、四种授权和两个原地址。"""
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
import hashlib
import json
import subprocess as sp
import ReviewDisclosure as build

build.NAME = "ReviewRepeat"
root, here = build.ROOT, build.HERE


def stamp():
    m = build.stamp(root)
    for name in ("ModuleEvents", "ModuleFaces", "ModuleCycle"):
        m["source"][name] = build.sha(root/"Protagonist"/(name+".lean"))
    return m


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--out", type=Path)
    parser.add_argument("--forward", type=Path, default=root/".lake/build/bin/forward.exe")
    args = parser.parse_args()
    lock = stamp()
    cases, hashes = [], []
    for second, commands in zip([True, False], json.loads((here/"ReviewRepeat.json").read_bytes()), strict=True):
        raw = "".join(json.dumps(q, ensure_ascii=False, separators=(",", ":"))+"\n" for q in commands)
        data = sp.check_output([args.forward], input=raw.encode("utf8"))
        hashes.append(hashlib.sha256(data).hexdigest())
        init, expanded, final = [json.loads(line)["ok"] for line in data.splitlines()]
        log = final["log"]
        if not (init["id"] == 0 and len(log) == (109 if second else 100) and
                log[89]["after"]["deathRequests"] == ([[89, "医生"]] if second else [[89, "医生"], [89, None]]) and
                log[90]["after"]["dead"] == ["医生"] and
                (not second or log[93]["after"]["deathRequests"] == [[93, None]])):
            raise ValueError("原步错位")
        cases.append(dict(second=second, config=commands[0]["config"], labels=expanded["labels"]))
    with TemporaryDirectory(dir=here) as tmp:
        f = Path(tmp)/"cases.json"
        f.write_text(json.dumps(cases, ensure_ascii=False), encoding="utf8")
        exe = build.link(root, Path(tmp))
        results = [json.loads(line) for line in sp.check_output([exe, f], cwd=root).splitlines()]
    expected = [(second, cut, seat) for second in (True, False)
                for cut in ([89,91,94,95,97] if second else [89,90,91,93])
                for seat in ["0","1","2","joint"]]
    if [(r["second"], r["cut"], r["seat"]) for r in results] != expected:
        raise ValueError("缺少截点或授权")
    for r in results:
        i = r["index"]
        if not (r["kept"] == [True, True] and r["H"] == 3*i and r["F"] == 3*(i*(i+1)//2+i)+1 and
                i == r["offset"] * r["width"] + r["panel"]):
            raise ValueError("原位失配")
    if lock != stamp():
        raise ValueError("复验过程中对象发生变化")
    print(len(results), "个真实授权截点，两个原址均保留")
    if args.out:
        with args.out.open("x", encoding="utf8") as f:
            json.dump(dict(checked=lock, forward=build.sha(args.forward), replies=hashes, cases=results),
                      f, ensure_ascii=False, indent=2)
            f.write("\n")


if __name__ == "__main__":
    main()
