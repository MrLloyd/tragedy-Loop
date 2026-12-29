"""用正式 forward 重放 MZ、LL，核对授权选择的先后、同时与单席删零。"""
from __future__ import annotations

import argparse
import json
from pathlib import Path

from protocol import HERE, LEAN, SEATS, canonical, client


def fixtures():
    """只取旧输入的制作与原始标签，不沿用旧句柄或展平后的预期答案。"""
    rows = (HERE / "choice-events.jsonl").read_bytes().splitlines()

    def load(line, event, actor):
        init, replay = map(json.loads, rows[line - 1:line + 1])
        assert init["op"] == "initialize" and replay["op"] == "replay"
        c = init["config"]
        item, = c["calendar"]
        assert (item["event"], item["actor"]) == (event, actor)
        return c, replay["labels"]

    for line, event, start in ((1, "MZ.E7", 133), (85, "LL.E2", 135)):
        c, labels = load(line, event, "教主")
        d, together = load(line + 14, event, "临时工")
        assert labels[:start] == together[:start]
        # 只交换事件中的两遍输入。LL 的指派与被指派席的选人一起交换。
        picks = [i for i in range(start, len(labels)) if labels[i] != "auto"]
        assert picks == ([133, 137] if event == "MZ.E7" else [135, 139, 143, 147])
        reverse = labels.copy()
        half = len(picks) // 2
        for a, b in zip(picks[:half], picks[half:]):
            reverse[a], reverse[b] = labels[b], labels[a]
        yield event, start, ((c, labels), (c, reverse), (d, together))


def read(oracle, handle, length):
    """独立读三份单席记录，逐席与原有消息投影及联合删零结果比较。"""
    req = dict(op="observeGrouped", id=handle, length=length)
    joint = oracle(dict(req, audience="joint", authorized=True))
    assert set(joint) == {"views", "choiceGroups"} and len(joint["views"]) == 3
    groups = joint["choiceGroups"]
    for v in groups:
        assert len(v) == 3 and any(v) and all(type(n) is int and n >= 0 for n in v), v
    for i, seat in enumerate(SEATS):
        view = oracle(dict(op="observe", id=handle, seat=seat, length=length))
        assert view["initial"]["secret"] is None and joint["views"][i] == view
        own = [[v[i]] for v in groups if v[i]]
        assert sum(v[0] for v in own) == sum(k == "选择" for k, _ in view["messages"])
        single = oracle(dict(req, audience=seat))
        assert single == dict(views=[view], choiceGroups=own), (length, seat)
    return joint


def replay(oracle, case, start, expected):
    config, labels = case
    root = oracle(dict(op="initialize", config=config))["id"]
    handle = oracle(dict(op="replay", id=root, labels=labels))["id"]
    before = read(oracle, handle, start)
    groups = before["choiceGroups"].copy()
    messages = [v["messages"].copy() for v in before["views"]]
    # 每一次 J 指派和主人公齐参都在其整步末核对，杜绝用后来的信息补全前缀。
    for step, receipts in expected:
        pick = labels[step - 1]["pick"]
        assert pick["arg"]["choice"]["name"] == "事件参数"
        assert pick["group"] == (sorted({seat for seat, _ in receipts}) or ["J"])
        if receipts:
            vector = [0, 0, 0]
            for seat, target in receipts:
                vector[int(seat)] += 1
                messages[int(seat)].append(["选择", [target]])
            groups.append(vector)
        seen = read(oracle, handle, step)
        assert seen["choiceGroups"] == groups, (step, seen["choiceGroups"], groups)
        assert [v["messages"] for v in seen["views"]] == messages, step
    end = read(oracle, handle, len(labels))
    assert end["choiceGroups"] == groups
    for view, prefix in zip(end["views"], messages):
        assert view["messages"][:len(prefix)] == prefix
        assert any(k == "无现象" for k, _ in view["messages"][len(prefix):])
    return before, [canonical(v) for v in end["views"]]


def verify(forward, *, cwd=None, env=None):
    if not __debug__:
        raise RuntimeError("验收必须开启断言")
    school, hospital = ("2", "学校"), ("2", "医院")
    zero, one = ("0", "女学生"), ("1", "女学生")
    expected = {
        "MZ.E7": (
            [(134, [school]), (138, [hospital])],
            [(134, [hospital]), (138, [school])],
            [(134, [school, hospital])],
        ),
        "LL.E2": (
            [(136, []), (140, [zero]), (144, []), (148, [one])],
            [(136, []), (140, [one]), (144, []), (148, [zero])],
            [(136, []), (140, [zero, one])],
        ),
    }
    with client(forward, cwd, env, oracle=True) as oracle:
        for event, start, cases in fixtures():
            results = [replay(oracle, case, start, steps)
                       for case, steps in zip(cases, expected[event], strict=True)]
            (base, ordered), (other, reverse), (both, together) = results
            assert base == other == both
            # 即使消息投影相同，前缀检查仍须区分以上各组。
            assert ordered == together
            if event == "LL.E2":
                assert ordered == reverse
            else:
                assert ordered[:2] == reverse[:2] and ordered[2] != reverse[2]
            print(event, "先后、反序、齐参与三席和单席投影通过", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--forward", type=Path, default=LEAN / ".lake/build/bin/forward.exe")
    verify(parser.parse_args().forward.resolve())
