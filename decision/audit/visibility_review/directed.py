"""快速定向复算，复用独立检查的通信与摘要门禁。"""
from dataclasses import replace
import json
import subprocess
from unittest.mock import patch
import check as c

q = c.query


def run():
    c.baseline()
    with subprocess.Popen([c.r.exe], stdin=-1, stdout=-1, encoding="utf8") as c.proc, \
            patch("decision.visibility.hash", return_value=0, create=True):
        for name, config, moves, win in c.r.fixtures():
            if name not in ("丙", "癸转"):
                continue
            start = q("initialize", config=config)["id"]
            run = q("expand", start, labels=moves)
            end = run["result"]["id"]
            assert q("outcome", end) == win
            log = q("state", end)["log"]
            session = c.Session(q)

            def at(n):
                h = q("replay", start, labels=run["labels"][:n])["id"]
                return session.refresh(h)

            def reports(kind):
                return [(i,m["audience"],m["args"]) for i,e in enumerate(log,1)
                        for m in e["messages"] if m["kind"] == kind]

            if name == "丙":
                private = reports("轮末失败依据")
                assert [(a,v) for _,a,v in private] == [(["J"],["FS.R2"])]*2
                assert [(a,v) for _,a,v in reports("失败")] == [(c.S,[])]*2
                cuts = [i for i,l in enumerate(run["labels"]) if isinstance(l,dict)
                        and l["pick"]["group"] == ["J"] and "play" in l["pick"]["arg"]]
                first, second = map(at,cuts)
                assert cuts[0] < private[0][0] < cuts[1] < private[1][0]
                assert not session.permits(first,"J") and session.permits(second,"J")
                assert first.payloads != second.payloads
                data = json.loads(second.payloads[0])
                assert data["messages"].count(["轮末失败依据",["FS.R2"]]) == 1
                assert sum(k == "手牌" for k,_ in data["messages"]) == 2
                assert all(k != "轮末失败依据" for k,_ in second.record.public.messages)
                original, = second.inputs
                changed = replace(original,settings=original.settings[:-1]+(1,))
                assert session._cache.prepare(changed) != second.payloads[0]
                assert session._cache.prepare(original) is second.payloads[0]
                assert at(cuts[0]).payloads == first.payloads
                print("丙 J 放置",cuts,"私报",[i for i,_,_ in private],"回看及种子碰撞通过")
            else:
                assert [(a,v) for _,a,v in reports("主人公死亡")] == [(c.S,[])]*2
                solo = at(97)
                assert session.permits(solo,"1") and not solo.window
                assert not at(98).inputs and not session.permits(solo,"1")
                joint = at(99)
                assert joint.window == ("0","2") and not joint.notice("1")
                assert all(not session.permits(joint,s) for s in c.S)
                assert at(97).payloads == solo.payloads
                print("癸转 两轮主死、独答关闭、普通资格与共同代表拒绝通过")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("须开启断言")
    run()
