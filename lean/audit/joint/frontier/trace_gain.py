"""用相同探针对 FS 实际的④结束到⑤结束作独立检查。"""
from collections import Counter
import argparse
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import trace as t


SAME = t.HERE.parent / "fixtures/same.json"


def requests(audience):
    cols = json.loads(SAME.read_bytes())["views"]
    selected = range(3) if audience == "joint" else [int(audience)]

    def sample(count, **control):
        views = []
        for seat in selected:
            col = cols[seat]
            msgs = col["messages"][:count]
            t.check(all(m[0] != "选择" for m in msgs), "应无选择组")
            t.check(msgs[15][1][-4:] == ["阶段", "=", "5", ";"], "④结束")
            if count == 18:
                t.check(msgs[16:] == [["盘面", ["实物", "学校", "密", "=", "1", ";"]],
                                      ["盘面", ["阶段", "=", "6", ";"]]], "学校密谋增加后⑤结束")
            views.append(dict(initial=col["initial"], messages=msgs, seat=str(seat)))
        return t.wire(dict(audience=audience, authorized=audience == "joint",
                           views=views, work=1, choiceGroups=[], **control))

    return (sample(16, op="open") + sample(18, op="append", version=1)
            + t.wire(dict(op="more", version=2, work=1)))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--out", type=Path)
    parser.add_argument("--root", type=Path, default=t.ROOT)
    args = parser.parse_args()
    t.ROOT = args.root.resolve()
    t.BUILD = t.ROOT/".lake/build"
    t.EXE = t.BUILD/"bin/protagonist.exe"
    t.IR = t.BUILD/"ir"
    locked = t.lock()
    totals = Counter()
    cases = []
    with TemporaryDirectory(dir=t.HERE) as tmp:
        probe, generated = t.build(Path(tmp))
        for audience in ["0","1","2","joint"]:
            data = requests(audience)
            item = t.collect(probe, "FS/K-F/"+audience, data, totals)
            response = list(map(json.loads, t.run(t.EXE, data)))
            t.check([r.get("boundary") for r in response[:2]] == ["④结束","⑤结束"], audience)
            keys = [len(r["results"]) for r in response]
            t.check(keys == [1,0,1], (audience,keys))
            rows = item["rows"]
            t.check(rows[1]["counts"]["firstAtOldPrefix"] > 0, "旧段没有首次访问")
            t.check(rows[2]["matched"] > 0, "未覆盖追加后的迟到证人")
            cases.append(dict(item,keyCounts=keys))
            print(item["case"], keys, flush=True)
    t.check(locked == t.lock(), "构建期间程序变化，本次未验收")
    result = dict(exe=locked[t.EXE.relative_to(t.ROOT).as_posix()],
                  objectManifest=t.sha(t.wire(locked)), instrumentedSources=generated,
                  files={p.name:t.sha(p.read_bytes()) for p in
                         [Path(__file__),Path(t.__file__),t.TRACE,SAME]},
                  totalsAfterOpen=totals,cases=cases)
    if args.out:
        with args.out.open("xb") as out:
            out.write(t.wire(result))
    print(len(cases), totals)


if __name__ == "__main__":
    try:
        main()
    except subprocess.TimeoutExpired as exc:
        raise SystemExit("外部测量截止，本轮中止，未验收") from exc
