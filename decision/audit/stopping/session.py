"""实际会话冒烟检查，不启动 HTTP，不创建席位凭据。"""
from check import base
from preview.adapter import Session, catalog
from decision.visibility import Session as Guard


def verify():
    base.prepare()
    for multi in (False, True):
        game = Session(multiplayer=multi)
        try:
            game.handle(dict(op="start",data=catalog()["modules"]["LL"]["sample"]))
            first = game.history[0]
            assert first.pc=="选队长"
            guard = Guard(lambda op,h,**kw: game.engine.call(op,id=h,**kw))
            a = guard.refresh(first.id)
            assert guard.notice(a,"0")=="首队长"
            game.handle(dict(op="pick",index=0))
            t = game.history[-1]
            b = guard.refresh(t.id)
            assert not guard.notice(a,"0")
            if multi:
                assert len(game.history)==1 and t.domain["mode"]=="选"
                assert any("draw" in edge["label"] for edge in
                           game.engine.call("state",id=t.id)["log"] if isinstance(edge["label"],dict))
                try:
                    game.handle(dict(op="undo"))
                except ValueError:
                    pass
                else:
                    raise AssertionError("房间不应撤回")
            else:
                assert t.domain["mode"]=="抽" and not b.inputs
                for seat in ("J",0,1,2):
                    view = game.handle(dict(op="page",viewer=seat))
                    assert ("characters" in view)==(seat=="J") and game.history[-1] is t
                    assert view["pc"]=="等待"
                game.handle(dict(op="pick",index=0))
                assert game.history[-1].domain["mode"]=="选"
                guard.refresh(game.history[-1].id)
                for prior in (t,first):
                    game.handle(dict(op="undo"))
                    assert game.history[-1] is prior
                    current = guard.refresh(prior.id)
                    assert not guard.notice(a,"0") and not guard.notice(b,"0")
                assert guard.notice(current,"0")=="首队长"
        finally:
            game.close()
    print("单机切席、抽取、两次撤回及房间代抽通过")


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("须开启断言")
    verify()
