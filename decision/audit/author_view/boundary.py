"""在原句柄和回看句柄上复核实际 Turn 的投影，检查最短静默差异。"""
from check import Engine, prepare, paths, recover, made_from, _project, fixture
from preview.adapter import Turn


def boundary(e, name, c, labels, flag):
    def query(op, id, **kw):
        return e.call(op, id=id, **kw)
    start = e.call("initialize", config=c)["id"]
    root = Turn(e, start, c)
    assert root.made == made_from(query("observe", start, seat="J")["initial"]["secret"])
    end = query("replay", start, labels=labels)["id"]
    edges = query("state", end)["log"]
    original = query("state", start)["now"]
    invalid = original.copy()
    del invalid["roleMap"]
    try:
        e.project(invalid, list(root.made))
    except ValueError:
        pass
    else:
        raise AssertionError("缺字段仍成功")
    for i, edge in enumerate(edges):
        before = edges[i-1]["after"] if i else original
        after = edge["after"]
        if set(before[flag]) == set(after[flag]):
            continue
        diff = set(before[flag]) ^ set(after[flag])
        assert len(diff) == 1
        left = query("replay", start, labels=labels[:i])["id"]
        right = query("step", left, label=labels[i])["id"]
        assert labels[i] == "auto"
        a,b = [_project(query,h) for h in (left,right)]
        assert a.author == b.author and a.public == b.public
        assert not any("J" in m["audience"] for m in edge["messages"])
        people = list(dict(before["board"]["roles"]))
        assert e.project(before,people)["characters"] == e.project(after,people)["characters"]
        print(name, i, i+1, flag, "相邻静默步仅此标记的一张卡改变，J 观察与身份查询相同")
        break
    else:
        raise AssertionError("未见标记变化")
    # 只在真正停下的人工节点构造适配视图。回看用旧句柄重新读取。
    stop = max(i for i,l in enumerate(labels) if isinstance(l,dict) and "pick" in l)
    h = query("replay",start,labels=labels[:stop])["id"]
    for handle in (h,start):
        turn = Turn(e,handle,c,root.made)
        view = turn.panel(viewer="J")["characters"]
        assert all("characters" not in turn.panel(viewer=s) for s in range(3))
        obs = query("observe",handle,seat="J")
        expected,_ = recover(obs["initial"]["secret"],obs["messages"])
        assert view.keys() == expected.keys()
        for person,row in view.items():
            assert row["made"] == root.made.get(person)
            assert {k:row[k] for k in expected[person]} == expected[person]
    print(name, "人工选择与开局回看通过")


def mixed(e):
    from check import directed, card, play, check, stats
    _, c, moves, _, _ = list(directed())[1]
    c["roster"].insert(0, card("临时工","平民","都市"))
    moves[2] = play("J",["不安+1","密谋+2","横向移动"],["临时工","医院","神社"])
    moves[3] = play("0",["友好+2"],["临时工"])
    check(e, "自动与人工", c, moves, None, False)
    assert stats["齐参中自动项"] == 1
    h = e.call("initialize",config=c)["id"]
    result = e.call("expand",id=h,labels=moves)
    log = e.call("state",id=result["result"]["id"])["log"]
    edge, = [x for x in log if x["label"] == moves[-1]]
    parts = [pair for pair, _ in edge["after"]["duskChoice"]]
    assert [who for who,_ in parts] == [[],["J"]]
    assert [(m["audience"],m["args"]) for m in edge["messages"] if m["kind"]=="选择"] == [tuple(parts[1])]
    print("九参数第一项自动，第二项 J 对应本席唯一槽")


def private(e):
    c, moves = fixture("events",99)
    h = e.call("initialize",config=c)["id"]
    h = e.call("replay",id=h,labels=moves[:139])["id"]
    first = moves[139]
    def args(l):
        return l["pick"]["arg"]["choice"]["args"]
    other = next(l for l in e.call("page",id=h,offset=0,size=100)
                 if args(l)[0] == args(first)[0] and args(l)[1] != args(first)[1]
                 and args(l)[2:] == args(first)[2:])
    def query(op,id,**kw):
        return e.call(op,id=id,**kw)
    handles = [query("step",h,label=l)["id"] for l in (first,other)]
    a,b = [_project(query,x) for x in handles]
    assert a.author == b.author and a.public == b.public
    assert a.author.actions == _project(query,h).author.actions
    changed = [s for s in "012" if query("observe",handles[0],seat=s)
               != query("observe",handles[1],seat=s)]
    assert changed == [args(first)[0]]
    print("LL 齐参更换一个私参，提交后仅本人观察变化，J 无新增行动")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("须开启断言")
    prepare()
    engine = Engine()
    try:
        mixed(engine)
        for name,c,l,_,_ in paths():
            if name in ("壬","双移"):
                boundary(engine,name,c,l,"free" if name=="壬" else "protection")
        private(engine)
    finally:
        engine.close()

