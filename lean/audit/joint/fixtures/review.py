"""独立反例。把待否定的简化直接交给正式正向模型检验。"""
import itertools
import json
from copy import deepcopy

from forward_fixtures import HERE, LEAN, SEATS, forward, observe


def replay(send, c, labels):
    start = send("initialize", config=c)["id"]
    return send("replay", id=start, labels=labels)["id"]


def letters(send):
    c = next(c for c in json.loads((LEAN / "tests/configs.json").read_text("utf8"))
             if c["m"] == "LL")
    start = send("initialize", config=c)["id"]
    leader = send("enabled", id=start)["labels"][0]
    before = send("replay", id=start, labels=[leader, "auto"])["id"]
    rows = {}
    for draw in send("enabled", id=before)["labels"]:
        end = send("replay", id=before, labels=[draw, "auto", "auto"])["id"]
        v = observe(send, end)
        assert all(i["messages"][-1][0] == "手牌" for i in v)
        order = "".join(next(a[0] for k, a in i["messages"] if k == "字母") for i in v)
        assert order == draw["draw"]["order"]
        rows[order] = v
    assert set(rows) == {"".join(p) for p in itertools.permutations("ABC")}
    for seat in range(3):
        for letter in "ABC":
            options = [rows[k][seat] for k in rows if k[seat] == letter]
            assert len(options) == 2 and options[0] == options[1]
    conflict = [rows["ABC"][0], rows["BAC"][1], rows["ABC"][2]]
    assert conflict not in rows.values()
    print("LL 首盘六行，每个单席字母两行，联合 AAC 无对应行")


def restore(send):
    t = json.loads((HERE / "same.json").read_text("utf8"))
    c = t["config"]
    c["title"] = "π:\u0000\n;/=测试😀"
    c["calendar"][0]["secret"] = "资格\n复原\t';'\\"
    end = replay(send, c, t["labels"])
    assert observe(send, end) == t["views"]
    for seat in SEATS:
        assert send("observe", id=end, seat=seat, length=4)["messages"][-1][0] == "手牌"
    lengths = [len(send("observe", id=end, seat="0", length=d)["messages"])
               for d in range(18)]
    assert lengths[3:5] == [4, 6] and lengths[13:15] == [9, 11]
    assert 5 not in lengths and 10 not in lengths
    print("任意秘密串样本逐席相等，复原、暗置两条原子边不可半截")
    other = deepcopy(t["labels"])
    hand = other[12]["pick"]["arg"]["play"]["cards"]
    assert hand[0] == ["不安+1", 1]
    hand[0][1] = 2
    variant = replay(send, c, other)
    assert observe(send, variant) == t["views"]
    assert send("observe", id=end, seat="J") != send("observe", id=variant, seat="J")
    print("J 的两个不安+1实例有不同私信，整段三主人公观察相同")
    early = deepcopy(t["labels"][:3])
    early[-1]["pick"]["arg"]["vote"]["giveUp"] = True
    cut = replay(send, c, early + ["auto"])
    for view in observe(send, cut):
        kinds = [k for k, _ in view["messages"]]
        assert "复原" in kinds and "资格" in kinds and "手牌" not in kinds
    print("提前决战执行准备后有资格与复原，无首盘手牌")


def reuse(send):
    menus = []
    views = []
    for case in ("same", "spent"):
        t = json.loads((HERE / f"{case}.json").read_text("utf8"))
        h = replay(send, t["config"], t["labels"][:90])
        menus.append(send("enabled", id=h)["labels"])
        views.append(observe(send, h))
    assert views[0] == views[1] and menus[0] != menus[1]
    school = dict(pick=dict(group=["J"], arg=dict(choice=dict(name="能力", args=["FS.R6", "密", "", "学校"]))))
    assert school in menus[0] and school not in menus[1]
    print("第 90 边同观察，学校密谋动作域不同")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("测试必须开启断言")
    with forward(LEAN / ".lake/build/bin/forward.exe") as send:
        letters(send)
        restore(send)
        reuse(send)
