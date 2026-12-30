"""补充实验。用两局独立进程核票，自动点只做拒绝测试。"""
from contextlib import closing
from unittest.mock import patch

from check import (Engine, PlanningSession, paths, projection, predict, closed,
                   stats, H, ALL, area, replay)


def inspect_internal(e, start, move):
    a = e.call("step",id=start,label=move)["id"]
    b = e.call("step",id=a,label="auto")["id"]
    views = []
    for h in (a,b):
        log = e.call("state",id=h)["log"]
        p,pub,j,g,actions,key = projection(e,h,log)
        assert predict(p,pub,j)[4]
        views.append((key,j,g,actions))
    assert views[0]==views[1]
    assert e.call("domain",id=a)["mode"]=="自动"
    assert e.call("domain",id=b)["labels"]==[area(z) for z in ("医院","神社","都市","学校")]
    s = PlanningSession.offline(e)
    for h in (a,b):
        f = s.refresh(h)
        assert not f.payloads and all(s.select(f,x) is None for x in ALL)
    s.close()
    stats["自动与初区同观"] += 1


def crossover():
    with closing(Engine()) as a, closing(Engine()) as b:
        c,m = next((c,m) for name,c,m in paths() if name=="基础011")
        x = a.call("initialize",config=c)["id"]
        y = b.call("initialize",config=replay.fs([2])[0])["id"]
        assert x==y
        inspect_internal(a,x,m[0])
        left,right = PlanningSession.offline(a),PlanningSession.offline(b)
        f,g = left.refresh(x),right.refresh(y)
        t,u = left.select(f,"0"),right.select(g,"0")
        assert left.inputs(t,"0") and right.inputs(u,"0")
        closed(left,u,"0")
        closed(right,t,"0")
        assert not left.select(g,"0")
        closed(left,t,"0")
        left.close()
        assert right.inputs(u,"0")
        right.close()
        stats["跨局同号互拒"] += 1


def replay_boundaries():
    for name,c,m in paths():
        if name not in ("基础011","BTX1","HSA0","庚","辛","基础001","癸转私选"):
            continue
        with closing(Engine()) as e:
            start = e.call("initialize",config=c)["id"]
            run = e.call("expand",id=start,labels=m)
            end = run["result"]["id"]
            log = e.call("state",id=end)["log"]
            assert [x["label"] for x in log]==run["labels"]
            for seat in ALL:
                assert e.call("observe",id=end,seat=seat,length=0)==e.call("observe",id=start,seat=seat)
            if name=="基础001":
                # 让不同历史和相同槽落入同一桶，回看不能更换当前票。
                with patch("decision.visibility.hash",return_value=0,create=True):
                    s = PlanningSession.offline(e)
                    h = e.call("expand",id=start,labels=m[:11])["result"]["id"]
                    f = s.refresh(h)
                    t = s.select(f,"0")
                    cold = PlanningSession.offline(e).refresh(h)
                    assert s.inputs(t,"0")==cold.payloads and cold.payloads
                    assert s.review(start).payloads != cold.payloads
                    assert s.review(h).payloads == s.inputs(t,"0")==cold.payloads
                    for seat in ALL:
                        assert e.call("observe",id=end,seat=seat,length=56)==e.call("observe",id=h,seat=seat)
                    for op in ("observe","state","domain"):
                        for method in (s.refresh,s.review):
                            f = s.refresh(h)
                            t = s.select(f,"0")
                            assert t
                            real = s._query
                            def fail(k,*args,**kwargs):
                                if k==op:
                                    raise RuntimeError("模拟回查失败")
                                return real(k,*args,**kwargs)
                            with patch.object(s,"_query",fail):
                                try:
                                    method(h)
                                except RuntimeError:
                                    closed(s,t,"0")
                                    assert not s.select(f,"0")
                                    stats["异常撤销"] += 1
                                else:
                                    raise AssertionError("未拒绝")
                    s.close()
                    stats["强制同桶"] += 1
            for i,edge in enumerate(log):
                after = edge["after"]
                if after["pc"]=="轮末" and "最终日完" not in after["demands"]:
                    stats["未完日程转轮末"] += 1
                if after["pc"]=="轮初强制" and name=="BTX1":
                    loc = dict(after["loc"])
                    assert ("神灵" in loc)==(after["loop"]>=2)
                    assert "转校生" not in loc
                    stats["延迟登场复原"] += 1
                if after["pc"]=="轮初强制" and name=="基础011" and after["loop"]==2:
                    assert dict(after["loc"])["手下"]=="学校"
                    assert all("手下" not in msg["args"] for msg in edge["messages"] if msg["kind"]=="盘面")
                    assert sum(msg["kind"]=="初区" for x in log[:i] for msg in x["messages"])==2
                    stats["同区私报两次未重报"] += 1
                if name=="HSA0" and after["pc"]=="轮末":
                    assert "失败" in after["demands"] and "最终日完" not in after["demands"]
                    assert log[-1]["after"]["loop"]==2
                    stats["附着中断续轮"] += 1
    assert all(stats[k] for k in ("附着中断续轮","同区私报两次未重报","延迟登场复原"))


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("须开启断言")
    crossover()
    replay_boundaries()
    print(dict(stats))
