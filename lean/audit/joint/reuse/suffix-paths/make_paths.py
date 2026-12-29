"""用正式正向模型生成九条新路径，分别重放并形成四种权限的开局和追加。"""
import json
from pathlib import Path
import random
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent/"suffix-bench"))
from compare_builds import three
b, check, sha = three.b, three.check, three.sha
sys.path.insert(0, str(b.AUDIT))
import protocol
import random_latency

SEED = 291230
DEPTH = 24
MODULES = ("FS", "BTX", "BTX+", "MZ", "MC", "HSA", "WM", "AHR", "LL")
AUDIENCES = ("0", "1", "2", "joint")
FIXTURES = HERE / "paths.json"


def require_file(path, digest):
    data = path.read_bytes()
    check(sha(data) == digest, path.name)
    return data


def query(call, handle, a, append):
    joint = a == "joint"
    g = call(dict(op="observeGrouped", id=handle, audience=a, authorized=joint))
    seats = list("012") if joint else [a]
    check(g["views"] == [call(dict(op="observe",id=handle,seat=s)) for s in seats], "授权观察不同")
    check(all(v["initial"]["secret"] is None for v in g["views"]), "秘密制作泄露")
    q = protocol.request(g["views"], a) if joint else dict(op="open",work=1,audience=a,views=g["views"])
    q["choiceGroups"] = g["choiceGroups"]
    if append:
        q.update(op="append", version=1)
    return q


def extend(x, y):
    return len(x) <= len(y) and y[:len(x)] == x


def generate():
    if not __debug__:
        raise RuntimeError("必须启用断言")
    require_file(b.BIN/"forward.exe", b.FORWARD)
    require_file(b.AUDIT/"protocol.py","4474c64bb962e5a5c1b14153c479c24baa0f7553cbbff4621f2c77b737a0fede")
    require_file(b.AUDIT/"random_latency.py","e6e363787e2f79ffdd6eef8f07c0c3a4eb2f9eb3aa46ee6556a4ed83befc2bdc")
    configs = json.loads(require_file(b.LEAN/"tests/configs.json",
        "8437bd1d1709b70735b590f9e3e1c01b506f252469fa22a5b0bd4315179b7692"))
    check(sorted(c["m"] for c in configs) == sorted(MODULES), "九配置")
    rng = random.Random(SEED)
    rng.shuffle(configs)
    used, out = [], []
    for i, c in enumerate(configs, 1):
        sample = random_latency.sample(c, rng, True, used, DEPTH)
        config, path = sample["config"], sample["labels"]
        cut = len(protocol.kickoff(config))
        check(len(path) > cut, "未达中途")
        cases = []
        with protocol.client(b.BIN/"forward.exe",b.LEAN,None,oracle=True) as call:
            h = call(dict(op="initialize", config=config))["id"]
            early = call(dict(op="replay", id=h, labels=path[:cut]))["id"]
            late = call(dict(op="replay", id=early, labels=path[cut:]))["id"]
            separate = call(dict(op="replay", id=h, labels=path))["id"]
            state = call(dict(op="state",id=late))
            check(state == call(dict(op="state",id=separate)) and
                  [e["label"] for e in state["log"]] == path, "分段重放不一致")
            for a in AUDIENCES:
                x, y = query(call,early,a,False), query(call,late,a,True)
                check(extend(x["choiceGroups"],y["choiceGroups"]), "选择组")
                for u,v in zip(x["views"],y["views"],strict=True):
                    check(u["initial"]==v["initial"] and extend(u["messages"],v["messages"]), "非扩展")
                if sample["query"]["audience"] == a:
                    check(dict(sample["query"],op="append",version=1) == y, "重新取列有差异")
                cases.append(dict(id=f"{i}-{a}", start=x, update=y))
        print(i,c["m"],cut,len(path),len(cases))
        out.append(dict(module=c["m"],config=config,cut=cut,labels=path,cases=cases))
    return dict(seed=SEED,depth=DEPTH,version=b.FORWARD,paths=out)


if __name__ == "__main__":
    generated = json.dumps(generate(), ensure_ascii=False, separators=(",",":")).encode()+b"\n"
    if not FIXTURES.exists():
        with FIXTURES.open("xb") as f:
            f.write(generated)
    check(FIXTURES.read_bytes() == generated, "样本差异")
    print(sha(generated))
