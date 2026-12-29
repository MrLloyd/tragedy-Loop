"""离线复算 F4、G3、G6–8。仅复用历史制作与标签，不导入求解器、UI 或规则实现。"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

HOME = Path(__file__).resolve().parent
PEOPLE = ["0","1","2"]


def sha(file):
    return hashlib.sha256(file.read_bytes()).hexdigest()


def fixture(name, line):
    lines = (HOME.parent/"joint"/f"choice-{name}.jsonl").read_bytes().splitlines()
    first, replay = map(json.loads, lines[line-1:line+1])
    assert first["op"] == "initialize" and replay["op"] == "replay"
    return first["config"], replay["labels"]


def check(exe):
    with subprocess.Popen([exe], cwd=exe.parent, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                          encoding="utf8", env=dict(os.environ, PATH="")) as p:
        def ask(op, *, reject=False, **kw):
            print(json.dumps(dict(op=op, **kw), ensure_ascii=False), file=p.stdin, flush=True)
            r = json.loads(p.stdout.readline())
            if reject:
                assert "error" in r and "ok" not in r, r
                return r["error"]
            assert "ok" in r, (op,r)
            return r["ok"]

        def run(name, config, labels):
            root = ask("initialize", config=config)["id"]
            handle = ask("replay", id=root, labels=labels)["id"]
            log = ask("state", id=handle)["log"]
            assert [e["label"] for e in log] == labels
            key = json.dumps([config, labels], ensure_ascii=False, sort_keys=True).encode()
            print(name, flush=True)
            return handle, log, dict(name=name, length=len(log), input=hashlib.sha256(key).hexdigest())

        def observe(handle, n):
            req = dict(id=handle, length=n)
            joint = ask("observeGrouped", audience="joint", authorized=True, **req)
            assert set(joint) == {"choiceGroups","views"}
            groups = joint["choiceGroups"]
            assert all(len(v)==3 and any(v) and all(type(x)==int and x>=0 for x in v) for v in groups)
            for i, seat in enumerate(PEOPLE):
                raw = ask("observe", seat=seat, **req)
                assert raw["initial"]["secret"] is None and raw == joint["views"][i]
                own = [[v[i]] for v in groups if v[i]]
                assert sum(x for x, in own) == sum(k=="选择" for k,_ in raw["messages"])
                assert ask("observeGrouped", audience=seat, **req) == dict(choiceGroups=own, views=[raw])
            return joint

        results = []
        # G3、G6、G8。首日大小姐由学校横移到都市，与大人物、从者同区。
        for name, src, line, n, destinations in [
                ("MZ","visibility",63,61,["学校","学校"]),
                ("HSA","outside-observations",53,40,["医院","学校"])]:
            config, labels = fixture(src,line)
            if name=="MZ":
                labels[57]["pick"]["arg"]["play"]["cards"][0][0] = "横向移动"
            for who, dest in zip(["大人物","大小姐"], destinations):
                follow = dict(pick=dict(group=PEOPLE, arg=dict(choice=dict(name="跟随",args=[who]))))
                h, log, row = run(name+"-"+who,config,labels[:n]+[follow])
                split, finish = log[n-1:n+1]
                old = dict(split["after"]["loc"])
                mid = dict(split["after"]["settledLoc"])
                end = dict(finish["after"]["loc"])
                for k,z in zip(["大人物","大小姐"], destinations):
                    assert old[k]=="都市" and mid[k]==end[k]==z, (old,mid,end)
                assert old["从者"]==mid["从者"]=="都市" and end["从者"]==dest
                for e,expected in [(split,{"大人物","大小姐"}),(finish,{"从者"})]:
                    panel, = [m for m in e["messages"] if m["kind"]=="盘面"]
                    assert set(panel["audience"]) == set(PEOPLE+["J"])
                    assert set(panel["args"]) & {"大人物","大小姐","从者"} == expected, panel
                assert observe(h,n)["choiceGroups"] == observe(h,n+1)["choiceGroups"]
                results.append(dict(row, before=n, settled=mid, final=end))

        # G7。拒绝不计完成；不同的两个拒绝各触发一次 WM 槽增。
        c, ls = fixture("outside-observations",81)
        assert ls[37]==ls[40]
        h, log, row = run("WM-重试",c,ls[:44])
        for i,n in enumerate((39,42),1):
            z = log[n-1]["after"]
            assert z["meter"]==i and not z["friendUses"] and z["friendRejected"][0]==n-1
        results.append(dict(row, rejected=[39,42], meter=[1,2]))

        # G7、G8。⑤傀儡 AI 选择 E11，旧队长标签必须被拒。童谣取实际指定集。
        c, ls = fixture("outside-five",29)
        h, log, row = run("AHR-旧标签前缀",c,ls[:39])
        ask("step", id=h, label=ls[39], reject=True)
        ls[39] = dict(pick=dict(group=["J"],arg=dict(choice=dict(name="事件参数",args=["J","医生",";"]))))
        h, log, row = run("AHR-童谣",c,ls[:48])
        uses = [[[1,[1,"5"]],["J",["AI",1]]]]
        assert not log[32]["after"]["friendUses"]
        assert all(e["after"]["friendUses"]==uses for e in log[33:])
        assert observe(h,39)==observe(h,40)
        assert log[46]["after"]["dead"]==["医生"] and not log[46]["after"]["occurred"]
        results.append(dict(row, controller="J", completed=34, dead=["医生"]))

        # F4。MZ 队长减密两遍与双临时工齐参。LL 两席各自指定相同目标。
        for event, line, n, steps, receipts in [
                ("MZ.E7",1,133,[133,137],[("2","学校"),("2","医院")]),
                ("LL.E2",85,135,[139,147],[("0","女学生"),("1","女学生")])]:
            for kind in ["顺序","反序","齐参"]:
                c, ls = fixture("events",line + (14 if kind=="齐参" else 0))
                assert c["calendar"][0]["event"] == event
                picks = [i for i in range(n,len(ls)) if ls[i]!="auto"]
                if kind=="反序":
                    width = len(picks)//2
                    for a,b in zip(picks[:width],picks[width:]):
                        ls[a],ls[b] = ls[b],ls[a]
                expected = ({steps[0]:receipts} if kind=="齐参" else
                            dict(zip(steps,[[item] for item in (receipts[::-1] if kind=="反序" else receipts)])))
                h, log, row = run(event+kind,c,ls)
                ask("observeGrouped", audience="joint", id=h, reject=True)
                ask("observeGrouped", audience="J", authorized=True, id=h, reject=True)
                before = observe(h,n)
                if kind=="顺序":
                    common = before
                assert before == common
                groups = []
                messages = [v["messages"].copy() for v in before["views"]]
                for i in picks:
                    if i in expected:
                        counts = [0,0,0]
                        for seat, target in expected[i]:
                            counts[int(seat)] += 1
                            messages[int(seat)].append(["选择",[target]])
                        groups.append(counts)
                    mid = observe(h,i+1)
                    assert mid["choiceGroups"] == before["choiceGroups"] + groups
                    assert [v["messages"] for v in mid["views"]] == messages
                end = observe(h,len(log))
                assert end["choiceGroups"] == before["choiceGroups"] + groups
                for v,m in zip(end["views"],messages):
                    assert v["messages"][:len(m)] == m
                    assert any(k=="无现象" for k,_ in v["messages"][len(m):])
                results.append(dict(row, start=n, groups=groups))
        p.stdin.close()
        assert p.wait()==0
        return results


def main():
    if not __debug__:
        raise RuntimeError("须开启断言")
    parser = argparse.ArgumentParser()
    parser.add_argument("--record",action="store_true")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        exe = Path(tmp)/"algebra.exe"
        shutil.copyfile(HOME.parents[1]/".lake/build/bin/algebra.exe",exe)
        digest = sha(exe)
        report = dict(sha256=digest, cases=check(exe))
        assert len(report["cases"])==12 and sha(exe)==digest
    file = HOME/f"recalc-{digest[:10]}.json"
    if args.record:
        file.write_text(json.dumps(report, ensure_ascii=False, indent=1)+"\n",encoding="utf8")
    else:
        assert json.loads(file.read_bytes()) == report
    print("ADR-019 复算通过", digest)


if __name__=="__main__":
    main()
