"""对两条合法路径只做一次人工删行，验证完整发布前提。"""
from check import Engine, replay, area, card, evidence, read_panel, ALL
from copy import deepcopy


def trace(e, hand):
    c, moves = replay.fs([2,1])
    c.update(title=";", talk=0)
    c["calendar"][0]["note"] = "角色;手下;=;学校;活;"
    if hand:
        c["roster"].append(card("手下",None))
        moves.insert(11,area("学校"))
        moves.insert(1,area("学校"))
    h = e.call("initialize",config=c)["id"]
    p = e.call("observe",id=h,seat="0")["initial"]
    labels = e.call("expand",id=h,labels=moves)["labels"]
    pub, first, restores = [], None, []
    for label in labels:
        step = e.call("step",id=h,label=label)
        h = step["id"]
        for msg in step["entry"]["messages"]:
            if msg["audience"] != ALL:
                continue
            pub.append((msg["kind"],msg["args"]))
            if msg["kind"] == "盘面":
                cells = read_panel(msg["args"])
                if cells.get(("阶段",)) == ["轮初"]:
                    restores.append(("角色","手下") in cells)
        info = evidence(p,pub)
        if info[:2] == (2,"商议") and first is None:
            assert info[-1] == (not hand)
            actual = e.call("domain",id=h)
            assert actual["group"] == (["J"] if hand else list("012"))
            first = deepcopy(pub)
    assert restores == [hand,False]
    return p,first


def main():
    e = Engine()
    try:
        p,clean = trace(e,False)
        q,dirty = trace(e,True)
    finally:
        e.close()
    assert p == q and clean != dirty
    changed = 0
    row = ["角色","手下","=","学校","活",";"]
    for kind,args in dirty:
        if kind == "盘面" and ("角色","手下") in read_panel(args):
            i = args.index("手下")-1
            assert args[i:i+6] == row
            del args[i:i+6]
            changed += 1
    assert changed == 1 and dirty == clean and evidence(q,dirty)[-1]
    print("FS 两条正式路径首轮相差一行，删后第二轮入口完整 P 相等。原有手下第二次复原未重报。")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("复核需要断言")
    main()
