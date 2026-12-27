"""旧固定合法输入，从制作走到双临时工孤守。对照 81 条参数、提交、私信和四席投影。"""
from pathlib import Path
from tempfile import TemporaryDirectory
from concurrent.futures import ThreadPoolExecutor
import hashlib
import shutil
import sys

sys.path.insert(0, str(Path("tests").resolve()))
from Prefix import Client, run


def assigned_sources(after):
    actors = after["eventActors"]
    ids = after["sources"]
    assert actors == ["临时工", "临时工？"]
    assert len(ids) == len(set(ids)) == len(actors)
    rows = []
    for actor, effect in zip(actors, after["eventBatch"], strict=True):
        moves = effect[1][1][0]
        rows.extend(dict(card=x, dest=z, source=after["eventKey"] + "/" + actor)
                    for x, z in moves)
    assert after["moves"] == [[m["card"], m["dest"]] for m in rows]
    return rows


class Witness(Client):
    def __init__(self, binary, flat):
        super().__init__(str(binary))
        self.flat = flat
        self.children = []
        self.timeline = []

    def see(self, child):
        return [super(Witness, self).call("observe", id=child["id"], seat=seat)
                for seat in ("J", "0", "1", "2")]

    def call(self, op, **args):
        result = super().call(op, **args)
        if op == "state":
            state = result["now"]
            self.timeline.append([(e["label"], e["messages"], e["after"]["day"],
                                   e["after"]["phase"]) for e in result["log"]])
            if self.flat:
                state["board"] = dict(dead=state["dead"])
                state["leader"] = int(state["leader"])
        if op == "observe":
            self.timeline.append(result)
        if op == "step" and args["label"]["pick"]["arg"].get("choice", {}).get("name") == "孤守":
            entry = result["entry"]
            after = entry["after"]
            if self.flat:
                rows = assigned_sources(after)
                after["stack"] = [dict(submit=dict(batch=dict(moves=rows)))]
            else:
                rows = after["stack"][0]["submit"]["batch"]["moves"]
            committed = super().call("step", id=result["id"], label="auto")
            physical = committed["entry"]["after"]
            if self.flat:
                actual = dict(physical["loc"])
                assert set(after["sources"]).issubset(set(physical["used"]))
            else:
                actual = dict(physical["board"]["loc"])
            self.children.append((entry["label"], rows, entry["messages"], self.see(result),
                                  committed["entry"]["messages"], self.see(committed),actual))
        return result


def play(pair):
    binary, flat = pair
    client = Witness(binary, flat)
    try:
        run(client)
        assert len(client.children) == 81
        return client.timeline, client.children
    finally:
        client.p.stdin.close()
        client.p.wait()


def main():
    with TemporaryDirectory(dir=".", prefix="events-check-") as root:
        binary = (Path(root) / "algebra.exe").resolve()
        shutil.copyfile(".lake/build/bin/algebra.exe", binary)
        print("SHA256", hashlib.sha256(binary.read_bytes()).hexdigest())
        old = Path(".lake/build/bin/forward.exe").resolve()
        with ThreadPoolExecutor(max_workers=2) as pool:
            (x, baseline), (y, actual) = pool.map(play, [(old, False), (binary, True)])
        issue = False
        for i, (a,b) in enumerate(zip(x, y, strict=True)):
            if a != b and not issue:
                issue = True
                n = next((j for j,(e,f) in enumerate(zip(a,b)) if e != f), min(len(a),len(b)))
                print("前缀首差",i,n,a[max(0,n-3):n+4],b[max(0,n-3):n+4])
        for i, (a,b) in enumerate(zip(baseline, actual, strict=True)):
            for j, (u,v) in enumerate(zip(a,b,strict=True)):
                assert u == v, ("后继", i, j, str(u)[-260:], str(v)[-260:])
        print("Q3 保留 81/729 项。每项的两份三人选择、实际提交、四席投影一致。")
        assert not issue, "前缀有首差"


if __name__ == "__main__":
    main()
