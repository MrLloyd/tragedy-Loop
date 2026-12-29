"""按既有独立前缀比较两进程的事件轨迹、参数域和逐席观察。"""
from pathlib import Path
from control_binary import legacy
from concurrent.futures import ThreadPoolExecutor
from tempfile import TemporaryDirectory
import hashlib
import shutil
import sys

sys.path.insert(0, str(Path("tests").resolve()))
from Prefix import Client, event_prefix


class Witness(Client):
    def __init__(self, exe):
        super().__init__(exe)
        self.trace = []

    def call(self, op, **args):
        result = super().call(op, **args)
        if op == "state":
            summary = [(e["label"], e["messages"], e["after"]["phase"], e["after"]["day"])
                       for e in result["log"]]
            self.trace.append((op, summary))
            for seat in ["J", "0", "1", "2"]:
                self.trace.append((seat, super().call("observe", id=args["id"], seat=seat)))
        if op == "step":
            record = result["entry"]
            assert record["label"] == args["label"]
            self.trace.append(("child", (record["label"], record["messages"])))
            for seat in ["J", "0", "1", "2"]:
                self.trace.append((seat, super().call("observe", id=result["id"], seat=seat)))
        if op == "enabled" and result.get("labels") and any(
                label.get("pick", {}).get("arg", {}).get("choice", {}).get("name") == "事件参数"
                for label in result["labels"] if isinstance(label, dict)):
            self.trace.append((op, result))
        return result


def play(binary, module):
    client = Witness(str(binary))
    try:
        event_prefix(client, module)
        return client.trace
    finally:
        client.p.stdin.close()
        client.p.wait()


def compare(binary, module):
    expected = play(legacy(), module)
    actual = play(binary, module)
    for index, ((key, first), (key2, second)) in enumerate(zip(expected, actual, strict=True)):
        assert key == key2
        if key == "state":
            # ADR-019 第④阶段先公示非从者实移，下一步不重报。
            if module=="AHR":
                still=("auto", [], "4", 1)
                moved=("auto", [dict(kind="盘面",audience=["J","0","1","2"],
                                      args=["角色","护士","=","神社","活",";"])], "4", 1)
                assert first[17:19]==[still,moved]
                first[17:19]=[moved,still]
            for i, (x,y) in enumerate(zip(first, second, strict=True)):
                assert x == y, (module, i, x, y)
        else:
            assert first == second, (module, index, key)
    print(module, "既定合法前缀的逐边标签、消息、事件域和四席历史一致")


if __name__ == "__main__":
    with TemporaryDirectory(dir=".", prefix="events-check-") as root:
        binary = (Path(root) / "algebra.exe").resolve()
        shutil.copyfile(".lake/build/bin/algebra.exe", binary)
        print("SHA256", hashlib.sha256(binary.read_bytes()).hexdigest())
        with ThreadPoolExecutor(max_workers=3) as pool:
            list(pool.map(lambda m: compare(binary, m), ["MZ", "AHR", "MC"]))
