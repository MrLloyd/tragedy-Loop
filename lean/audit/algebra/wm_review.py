"""仅对独立副本发送制作和选择。预期见 wm-review.md 与 death-wm.md。"""
import argparse
import json
from pathlib import Path

from death_wm import check
from friendly_policy import ROOT, independent
from retry_raw import H, SEATS, labels, ASK, choice
from review_flow import script, card, day, end, play, pick


def fire(two_days):
    actors = [card("医生","魔女","医院"),card("职员","永生者","都市"),
              card("男学生","巫师","学校"),card("女学生","无面者","学校"),
              card("班长","传谣人","学校")]
    events = [day("WM",7,"灭绝之火","医生")]
    if two_days:
        events.append(dict(day("WM",7,"灭绝之火","男学生"),day=2))
    return dict(script("WM",3,[8,9],actors,events),loops=2,days=len(events))


def moves(target, leader):
    i,j,k = [str((leader+n)%3) for n in range(3)]
    return [play("J",["竖向移动","不安+1","横向移动"],["学校",target,"神社"]),
            play(i,["不安+1"],[target]),play(j,["友好+1"],["神社"]),
            play(k,["友好+1"],["学校"]),end("J"),end(i)]


def ai_labels():
    cfg = dict(fire(False),loops=1,days=2)
    cfg["roster"][1] = card("AI","永生者","都市")
    cfg["calendar"][0]["day"] = 2
    trail = [pick(H,"leader",i=0),end("J")]
    for i in [0,1]:
        acts = moves("医生",i)
        acts[1] = play(str(i),["友好+2" if i == 0 else "友好+1"],["AI"])
        trail += acts[:-1]
        if i == 0:
            trail += [end("0"),end("J")]
    return cfg,trail+[choice("1","友好","AI","1","都市","","2"),end("1")]


def traveler_labels(d):
    # 与 death-wm.md 相同制作，只改变 J 在第 9 阶段的最后一个选择。
    cfg = next(c for c in json.loads((ROOT/"tests/configs.json").read_text(encoding="utf8")) if c["m"] == "WM")
    cfg.update(x=["WM.R6","WM.R9"],d=d)
    agents = {a["name"]:a for a in cfg["roster"]}
    agents["职员"]["role"]["front"] = "杀人狂"
    agents["巫女"]["role"]["front"] = "时间旅者"
    before = [l for l,_ in labels(False,False) if d or "vote" not in l["pick"]["arg"]]
    return cfg,before + [ASK]*3 + [end("0"),choice("J","能力","巫女","失败","神社"),
                                    pick(H,"choice",name="放弃",args=[])]


def history(call, cfg, actions):
    assert call("validate",config=cfg)
    start = call("initialize",config=cfg)["id"]
    result = call("expand",id=start,labels=actions)
    trace = result["labels"]
    assert [v for v in trace if v != "auto"] == actions
    last = result["result"]["id"]
    end_state = call("state",id=last)
    replay = call("replay",id=start,labels=trace)["id"]
    assert call("state",id=replay) == end_state
    rows = end_state["log"]
    assert [r["label"] for r in rows] == trace
    for seat in SEATS:
        obs = call("observe",id=last,seat=seat)
        assert obs == call("observe",id=replay,seat=seat)
        assert obs["messages"] == [[m["kind"],m["args"]] for r in rows
                                   for m in r["messages"] if seat in m["audience"]]
    return last,rows


def msgs(rows, kind):
    return [m["args"] for r in rows for m in r["messages"] if m["kind"] == kind]


def fire_result(rows, loop, date, kind):
    here = [r for r in rows if (r["after"]["loop"],r["after"]["day"]) == (loop,date)]
    expected = "未发生" if kind == "未发生" else "发生"
    assert msgs(here,"事件") == [["灭绝之火",expected]]
    assert msgs(here,"无现象") == ([["灭绝之火"]] if kind == "重复" else [])
    assert msgs(here,"主人公死亡") == ([[]] if kind == "首发" else [])
    corpses = {"医生","男学生","班长"} if kind == "首发" else set()
    assert set(here[-1]["after"]["dead"]) == corpses
    for m in [m for r in here for m in r["messages"] if m["kind"] in ["事件","无现象","主人公死亡"]]:
        assert set(m["audience"]) == set(SEATS)


def cross(call, first, two_days):
    seq = [pick(H,"leader",i=0),end("J")]
    seq += moves("医生" if first else "医院",0)
    if not first:
        seq.append(end("J"))
    seq += [end("J")] + moves("医生",0 if first else 1)
    if first:
        seq.append(end("J"))
    if two_days:
        seq += moves("男学生",1)
    last,rows = history(call,fire(two_days),seq)
    fire_result(rows,1,1,"首发" if first else "未发生")
    fire_result(rows,2,1,"重复" if first else "首发")
    if two_days:
        fire_result(rows,2,2,"首发")
    assert all(r["after"]["meter"] == 0 for r in rows)
    restart = next(r["after"] for r in rows if r["after"]["loop"] == 2 and r["after"]["phase"] == "轮初")
    assert restart["leader"] == ("0" if first else "1")
    assert restart["dead"] == [] and restart["occurred"] == ([1] if first else [])
    assert rows[-1]["after"]["occurred"] == [1]*(1+first) + [2]*two_days
    assert call("outcome",id=last) == ["J"]
    print(f"灭绝之火 首轮发生={first} 另日同名={two_days}，{len(rows)} 步")


def ai(call):
    last,rows = history(call,*ai_labels())
    assert msgs(rows,"友好声明") == [["AI","1"]]
    after = next(r["after"] for r in rows if r["after"]["friendUses"])
    assert after["phase"] == "6" and after["friendUses"] == [[[1,[2,"6"]],["1",["AI",1]]]]
    assert after["dead"] == after["occurred"] == after["demands"] == []
    fire_result(rows,1,2,"首发")
    assert rows[-1]["after"]["occurred"] == [2]
    assert call("outcome",id=last) == ["J"]
    print(f"AI 已完成但未占首发，同日真实事件三死及主死，{len(rows)} 步")


def interrupt(call, d):
    last,rows = history(call,*traveler_labels(d))
    take = next(i for i,r in enumerate(rows) if r["label"] == choice("J","能力","巫女","失败","神社"))
    before = rows[take-1]["after"]
    assert (before["phase"],before["meter"],before["dead"],before["demands"]) == ("9",4,["刑警"],[])
    assert msgs(rows[:take],"失败") == [] and msgs(rows[take:],"失败") == [[]]
    assert msgs(rows,"主人公死亡") == []
    assert all(r["after"]["loop"] == 1 for r in rows)
    if d:
        assert rows[-1]["after"]["phase"] == "答题" and call("outcome",id=last) is None
    else:
        assert call("outcome",id=last) == ["J"]
    print(f"时间旅者中断，无日末补死，跳过余轮 d={d}，{len(rows)} 步")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("exe",nargs="?",type=Path,default=ROOT/".lake/build/bin/algebra.exe")
    with independent(ap.parse_args().exe.resolve()) as call:
        for d in [0,1]:
            check(call,d)
            interrupt(call,d)
        for first,two_days in [(True,False),(False,False),(True,True)]:
            cross(call,first,two_days)
        ai(call)


if __name__ == "__main__":
    main()
