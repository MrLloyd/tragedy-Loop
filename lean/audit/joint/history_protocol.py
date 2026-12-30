"""向实际进程提交完整记录。真实行号仅用于截取独立的已授权观察。"""
import argparse
from copy import deepcopy
import json
from pathlib import Path
from protocol import HERE, LEAN, FIXTURES, client, request, more, prefix, expect

def run(origin):
    native = LEAN / ".lake/build/bin/protagonist.exe"
    case = json.loads((FIXTURES / "same.json").read_bytes())
    views = case["views"]
    def sample(n, version=None, a="0"):
        return request(prefix(views,n), a, version=version)
    with client(native, None, None) as send:
        start = expect(send(sample(6)), "partial", 1)
        assert start["boundary"] == "复原发牌" and start["results"]
        tmp = send(dict(sample(10,1),mode="temporary"))
        assert tmp["version"] is None and tmp["temporary"] and not tmp["results"]
        expect(send(more(1)), "partial", 1)
        expect(send(dict(sample(9,1),mode="auto")), "partial", 2)
        logged = expect(send(dict(sample(11,2),mode="auto")), "recorded", 2)
        assert logged["boundary"] == "③放置"
        expect(send(sample(9,2)), "invalid", 2)
        expect(send(sample(11,1)), "invalid", 2)
        expect(send(more(2)), "partial", 2)
        expect(send(sample(11,2)), "partial", 3)
        expect(send(more(2)), "invalid", 3)
        print("临查无命中不污染，②整批后查，③完整记录不覆盖起点，旧版拒绝")
    with client(native, None, None) as send:
        bad = sample(6,a="joint")
        bad["views"][0]["messages"].append(["选择",["学校"]])
        bad["views"][1]["messages"].append(["选择",["医院"]])
        seq = dict(bad,choiceGroups=[[1,0,0],[0,1,0]])
        joint = dict(bad,choiceGroups=[[1,1,0]])
        for rows in (None, [[0,0,0]], [[1,0,1]], [[1,1]], [[1,0,0],[0,0,0],[0,1,0]]):
            expect(send(bad if rows is None else dict(bad,choiceGroups=rows)), "invalid")
        for obj in (dict(seq,authorized=False),dict(seq,views=seq["views"][::-1])):
            expect(send(obj),"invalid")
        expect(send(seq),"partial",1)
        for obj in (joint,dict(seq,choiceGroups=[[0,1,0],[1,0,0]])):
            expect(send(dict(obj,op="append",version=1)),"invalid",1)
        expect(send(more()),"partial",1)
        expect(send(joint),"partial",2)
        old=deepcopy(seq)
        old["views"][1]["messages"].pop()
        old["choiceGroups"].pop()
        expect(send(old),"partial",3)
        expect(send(dict(joint,op="append",version=3)),"invalid",3)
        expect(send(more(3)),"partial",3)
        print("缺组、空组、列和、错序、越权、补组和改组均拒绝，更正重开")
    with client(native,None,None) as send, client(origin,None,None,oracle=True) as oracle:
        for v,m in enumerate(["FS","LL"],1):
            c = next(x for x in json.loads((LEAN/"tests/configs.json").read_bytes()) if x["m"] == m)
            initial = oracle(dict(op="initialize",config=c))["id"]
            grouped = oracle(dict(op="observeGrouped",audience="joint",authorized=True,id=initial))
            assert all(not col["messages"] for col in grouped["views"])
            ans = expect(send(request(grouped["views"],"joint")),"partial",v)
            assert ans["boundary"] == "初见"
            print(m, "联合初见受理，未从未抽的字母推矛盾")
    with client(native,None,None) as send:
        empty = expect(send(sample(10)), "partial", 1)
        assert not empty["results"] and not empty["complete"]
        corrected = expect(send(sample(11,1)), "partial", 2)
        assert corrected["results"] and corrected["results"] == send(sample(11))["results"]
        print("第14步发布中途截断为空，补齐与从根重开相同")
    example = [json.loads(x) for x in (HERE/"example.jsonl").read_bytes().splitlines()]
    with client(native,None,None) as send, client(native,None,None) as other:
        a,b,c = [send(x) for x in example]
        assert [len(x["results"]) for x in [a,b,c]] == [1,1,0]
        assert [x["version"] for x in [a,b,c]] == [1,2,2]
        reopen = {k:v for k,v in example[1].items() if k!="version"}
        assert b["results"] == other(dict(reopen,op="open"))["results"]
        combined=send(sample(6))
        assert combined["version"]==3
        small=send(more(3,3))
        large=other(dict(sample(6),work=4))
        assert combined["results"]+small["results"]==large["results"]
        print("新版首批即恢复同键，续批不重发，首层、完整页及原串格的 1+3 与 4 一致")

if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("请开启断言")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--forward", type=Path, default=LEAN / ".lake/build/bin/forward.exe")
    run(parser.parse_args().forward.resolve())
