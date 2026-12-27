"""从 F2 公开制作经原生协议复核 G7 的原始与有效路径。"""
import argparse
from contextlib import contextmanager
from hashlib import sha256
import json
from pathlib import Path
import shutil
import subprocess
import tempfile
import time
from retry_raw import H, SEATS, labels, ASK, NO, UP, DOWN, choice, pick, ROOT


@contextmanager
def independent(source):
    with tempfile.TemporaryDirectory(prefix="friendly-", dir=Path(__file__).resolve().parent) as root:
        exe = Path(root) / "algebra.exe"
        shutil.copyfile(source, exe)
        print("exe", sha256(exe.read_bytes()).hexdigest(), flush=True)
        with subprocess.Popen([exe], cwd=root, encoding="utf8", stdin=subprocess.PIPE,
                              stdout=subprocess.PIPE) as proc:
            def call(op, **kw):
                proc.stdin.write(json.dumps(dict(op=op, **kw), ensure_ascii=False) + "\n")
                proc.stdin.flush()
                result = json.loads(proc.stdout.readline())
                if "ok" not in result:
                    raise RuntimeError((op, result, kw.get("label")))
                return result["ok"]
            try:
                yield call
            finally:
                proc.stdin.close()
                proc.wait()
                for delay in (0.15, 0.30, 0.60, 1.2, 2.4, 4.8, 6.0):
                    try:
                        exe.unlink()
                        break
                    except PermissionError:
                        time.sleep(delay)


END = choice("0", "结束")
OTHER = choice("0", "友好", "女学生", "1", "学校", "", "班长")
THIRD = choice("0", "友好", "女学生", "1", "学校", "", "大小姐")


def configuration(n, ordinary=False):
    cfg = next(x for x in json.loads((ROOT / "tests/configs.json").read_text(encoding="utf8"))
               if x["m"] == "WM")
    cfg["loops"] = 2
    by_name = {x["name"]: x for x in cfg["roster"]}
    if ordinary:
        girl, detective = by_name["女学生"], by_name["刑警"]
        girl["role"], detective["role"] = detective["role"], girl["role"]
    extra = [("学者","医院"),("班长","学校"),("护士","医院"),("大小姐","学校"),
             ("教师","学校"),("从者","学校")]
    for name, origin in extra[:n-6]:
        cfg["roster"].append(dict(name=name, role=dict(front="平民", back=None), origin=origin, sources=[]))
    return cfg


def compare(call, i, raw, kept):
    assert call("domain", id=i)["labels"] == raw, call("domain", id=i)
    menu = call("effective", id=i)["labels"]
    assert menu == kept, (menu, kept)
    assert call("effectivePage", id=i, offset=0, size=1) == kept[:1]
    assert call("effectivePage", id=i, offset=1, size=100) == kept[1:]
    assert call("effectivePage", id=i, offset=len(kept), size=1) == []


def protects(call, ordinary):
    cfg = next(c for c in json.loads((ROOT/"tests/configs.json").read_text(encoding="utf8"))
               if c["m"] == "FS")
    cfg.update(days=3, extra={}, y="FS.R1" if ordinary else "FS.R2", x=["FS.R6"])
    cfg["roster"][0]["role"]["front"] = "平民" if ordinary else "关键人物"
    cfg["roster"][1]["role"]["front"] = "平民"
    cfg["roster"].append(dict(name="刑警", role=dict(front="主谋" if ordinary else "邪教徒", back=None),
                              origin="都市", sources=[]))
    assert call("validate",config=cfg)
    start = call("initialize",config=cfg)["id"]
    front = [a for a,_ in labels(False,False)]
    i = call("expand",id=start,labels=front[:3])["result"]["id"]
    for day in range(3):
        actions = front[3:7]
        actions[0]["pick"]["arg"]["play"].update(
            cards=[["竖向移动",1],["不安+1",1],["横向移动",1]],targets=["医院","男学生","学校"])
        actions[1]["pick"]["arg"]["play"].update(
            cards=[["友好+2" if day < 2 else "友好+1",1]],targets=["刑警"])
        for idx in range(3):
            actions[idx+1]["pick"]["group"] = [str((day+idx)%3)]
        if not ordinary:
            actions.append(choice("J","禁密","刑警","放弃",";"))
        i = call("expand",id=i,labels=actions+[choice("J","结束")])["result"]["id"]
        if day < 2:
            stop = [choice(str(day),"结束"),choice("J","结束")]
            i = call("expand",id=i,labels=stop)["result"]["id"]
    a,b = [choice("2","友好","刑警","2","都市","",x) for x in ("刑警","职员")]
    end = choice("2","结束")
    raw = [end,a,b]
    compare(call, i, raw, raw)
    def reject(j, request):
        tail = call("step",id=j,label=request)["id"]
        resp = [choice("J","接受"),NO] if ordinary else ["auto"]
        compare(call, tail, resp, resp)
        reply = call("step",id=tail,label=resp[-1])
        return call("step",id=reply["id"],label="auto")["id"]
    first = reject(i,a)
    compare(call, first, raw, [end,b])
    both = reject(first,b)
    compare(call, both, raw, [end])
    compare(call, reject(i,b), raw, [end,a])
    compare(call, first, raw, [end,b])
    third = reject(both,a)
    compare(call, third, raw, [end])
    cycle = [u for v in (a,b,a) for u in [v,NO if ordinary else "auto","auto"]]
    again = call("replay",id=i,labels=cycle)["id"]
    assert call("state",id=again) == call("state",id=third)
    suffix = {}
    for seat in SEATS:
        before = call("observe",id=i,seat=seat)["messages"]
        suffix[seat] = call("observe",id=again,seat=seat)["messages"][len(before):]
        assert suffix[seat].count(["拒绝",["刑警"]]) == 3
    print("FS 刑警保护甲乙甲、改选乙后恢复甲，普通",ordinary,flush=True)
    return suffix


def exercise(call, n, ordinary=False):
    cfg = configuration(n, ordinary)
    assert call("validate", config=cfg)
    start = call("initialize", config=cfg)["id"]
    header = [label for label, _ in labels(n >= 7, ordinary)]
    expanded = call("expand", id=start, labels=header)
    head = expanded["result"]["id"]
    trace = expanded["labels"].copy()
    assert [x for x in trace if x != "auto"] == header
    normal = ([END, ASK] + ([OTHER] if n >= 8 else []) + ([THIRD] if n >= 10 else []) +
              ([DOWN, UP] if n >= 7 else []))
    ids = [head]
    compare(call, head, normal, normal)
    print(f"WM {n} 人 普通={ordinary} 初段 {len(trace)}", flush=True)
    for x in range(32):
        response = NO if ordinary else "auto"
        t = call("step", id=ids[-1], label=ASK)["id"]
        if x in (0, 29, 30):
            expected = [choice("J","接受"), NO] if ordinary else ["auto"]
            compare(call, t, expected, expected)
        issued = call("step", id=t, label=response)
        assert issued["entry"]["after"]["meter"] == x + 1 and issued["entry"]["after"]["raises"]
        back = call("step", id=issued["id"], label="auto")
        row = back["entry"]["after"]
        assert row["meter"] == x+1 and row["phase"] == "6" and not row["friendUses"]
        ids.append(back["id"])
        trace.extend([ASK, response, "auto"])
        if x in (0, 28, 29, 30, 31):
            compare(call, ids[-1], normal, normal if x < 29 else [u for u in normal if u != ASK])
    replay = call("replay", id=start, labels=trace)["id"]
    after = call("state", id=ids[-1])
    assert call("state", id=replay) == after
    observations = {}
    for seat in SEATS:
        before = call("observe", id=head, seat=seat)
        assert call("observe", id=ids[-1], seat=seat, length=len(expanded["labels"])) == before
        obs = call("observe", id=ids[-1], seat=seat)
        assert obs == call("observe", id=replay, seat=seat)
        suffix = []
        for x in range(1,33):
            suffix.append(["友好声明", ["女学生","1","男学生"]])
            if seat == "0":
                suffix.append(["参数", ["男学生"]])
            suffix.append(["盘面", ["槽", "=", str(x), ";"]])
            if ordinary and seat == "J":
                suffix.append(["选择", ["拒绝"]])
            suffix.append(["拒绝",["女学生"]])
        actual = obs["messages"][len(before["messages"]):]
        assert actual == suffix, (seat, actual[:8], actual[-8:])
        observations[seat] = obs
    if n >= 7:
        for at, label, to in [(29,UP,30),(30,DOWN,29),(31,DOWN,30)]:
            change = call("expand", id=ids[at], labels=[label])
            state = change["result"]
            row = state["entry"]["after"]
            assert row["meter"] == to and len(row["friendUses"]) == 1
            menus = [u for u in normal if u not in (UP,DOWN)]
            kept = [u for u in menus if u != ASK or to < 30 or at == 29]
            compare(call, state["id"], menus, kept)
            branch = call("replay", id=ids[at], labels=change["labels"])["id"]
            for seat in SEATS:
                assert call("observe", id=state["id"], seat=seat) == call("observe", id=branch, seat=seat)
        print("学者分支 29→30、30→29、31→30 重放与四席投影通过", flush=True)
    if n >= 8:
        other = call("expand", id=ids[30], labels=[OTHER] + ([NO] if ordinary else []))
        mid = other["result"]
        assert mid["entry"]["after"]["meter"] == 31
        compare(call, mid["id"], normal, [u for u in normal if u not in (ASK,OTHER)])
        if n >= 10:
            t = call("step",id=mid["id"],label=THIRD)["id"]
            resp = [choice("J","接受"),NO] if ordinary else ["auto"]
            compare(call,t,resp,resp)
            result = call("step",id=t,label=resp[-1])
            assert result["entry"]["after"]["meter"] == 32
            after = call("step",id=result["id"],label="auto")["id"]
            compare(call,after,normal,[END,DOWN,UP])
            suffix = other["labels"] + [THIRD, resp[-1], "auto"]
            replay = call("replay",id=ids[30],labels=suffix)["id"]
            assert call("state",id=after) == call("state",id=replay)
            for seat in SEATS:
                m = call("observe",id=after,seat=seat)["messages"]
                assert all(["盘面",["槽","=",x,";"]] in m for x in ["31","32"])
        repeat = call("expand", id=other["result"]["id"], labels=[ASK]+([NO] if ordinary else []))
        assert repeat["result"]["entry"]["after"]["meter"] == 32
    print("原始重放、响应、投影、分页、截回通过", len(trace), flush=True)
    return observations


def wizard(call, count):
    cfg = configuration(count)
    clerk, scholar = cfg["roster"][3], cfg["roster"][6]
    clerk["role"], scholar["role"] = scholar["role"], clerk["role"]
    assert call("validate", config=cfg)
    start = call("initialize", config=cfg)["id"]
    header = [a for a, _ in labels(True, False)]
    first = call("expand", id=start, labels=header+[ASK]*30)["result"]["id"]
    no, up = choice("0","放弃"), choice("0","加槽")
    for n in (30,31):
        row = call("expand", id=first, labels=[ASK]*(n-30)+[DOWN])["result"]
        assert row["entry"]["after"]["meter"] == n-1
        compare(call, row["id"], [no,up], [no,up] if n == 30 else [no])
        chosen = call("step", id=row["id"], label=up)
        assert chosen["entry"]["after"]["meter"] == n-1
        raised = call("step", id=chosen["id"], label="auto")
        assert raised["entry"]["after"]["meter"] == n
        assert call("step", id=row["id"], label=no)["entry"]["after"]["meter"] == n-1
    print(count, "人巫师在 29 可主动升槽，30 仅保留放弃，原始标签仍可到 31", flush=True)


def between(call):
    start = call("initialize", config=configuration(6))["id"]
    header = [a for a, _ in labels(False,False)]
    header[3]["pick"]["arg"]["play"]["targets"] = ["男学生","神社","医院"]
    branch = call("expand", id=start, labels=header+[ASK,END,choice("J","结束")])["result"]
    assert branch["entry"]["after"]["loop"] == 2
    restored = call("expand", id=branch["id"], labels=[header[1]])["result"]
    r = restored["entry"]["after"]
    assert (r["meter"],r["prevMeter"],r["day"]) == (1,1,1)
    print("首轮神社实密 2 触发失败，第二轮复原前后保留真实 EX=1", flush=True)
    tail = [END, choice("J","结束"), pick(H,"choice",name="放弃",args=[])]
    end = call("expand",id=start,labels=header+[ASK]*31+tail)
    high = end["result"]["entry"]["after"]
    assert (high["meter"], high["prevMeter"], high["loop"]) == (0,31,1)
    head = end["result"]["id"]
    assert "answer" in call("effectivePage",id=head,offset=0,size=1)[0]["pick"]["arg"]
    replay = call("replay",id=start,labels=end["labels"])["id"]
    assert call("state",id=replay) == call("state",id=head)
    print("改走 EX=31 发狂失败跳过余轮，决战保留快照 31", flush=True)


def compulsory(call, count):
    cfg = configuration(6)
    cfg["days"] = 2
    cfg["x"] = ["WM.R8","WM.R12"]
    cfg["calendar"] = [dict(day=2,title="发现",note="",secret="",event="WM.E3",actor="护士")]
    cfg["roster"].append(dict(name="护士",role=dict(front="目击者",back=None),origin="医院",sources=[]))
    if count == 12:
        cfg["roster"].extend(configuration(12)["roster"][i] for i in [6,7,9,10,11])
    assert call("validate", config=cfg)
    start = call("initialize", config=cfg)["id"]
    header = [a for a,_ in labels(False,False)]
    if count == 12:
        header.insert(2,choice("J", "轮初强制", "友"))
    second = header[-6:]
    second[0]["pick"]["arg"]["play"]["targets"][0] = "护士"
    second[1]["pick"]["arg"]["play"]["cards"][0][0] = "友好+1"
    second[3]["pick"]["arg"]["play"].update(cards=[["不安+1",1]],targets=["护士"])
    first = call("expand", id=start, labels=header+[END,choice("J","结束")])["result"]
    assert [["护士","不安"],2] in first["entry"]["after"]["tokens"]
    second[0]["pick"]["arg"]["play"]["cards"][1][0] = "密谋+1"
    for i,p in enumerate(second[1:4]):
        p["pick"]["group"] = [str((i+1)%3)]
    ask = choice("1","友好","女学生","1","学校","","男学生")
    end = choice("1","结束")
    reached = call("expand", id=first["id"], labels=second+[ask]*30)["result"]
    assert [["护士","不安"],4] in reached["entry"]["after"]["tokens"]
    others = [] if count == 7 else [choice("1","友好","女学生","1","学校","",a) for a in ("班长","大小姐")]
    compare(call, reached["id"], [end,ask]+others, [end]+others)
    final = call("expand", id=reached["id"], labels=[end])
    assert all(x == "auto" for x in final["labels"][1:])
    row = final["result"]
    state = call("state", id=row["id"])
    assert state["now"]["meter"] == 32 and state["now"]["dead"] == ["护士"]
    assert state["now"]["raises"]
    replay = call("replay",id=reached["id"],labels=final["labels"])["id"]
    assert state == call("state",id=replay)
    tail = state["log"][-len(final["labels"]):]
    levels = []
    for edge in tail:
        x = edge["after"]["meter"]
        if not levels or x != levels[-1]:
            levels.append(x)
    assert levels == [30,31,32]
    for seat in SEATS:
        before = call("observe",id=reached["id"],seat=seat)["messages"]
        suffix = call("observe",id=row["id"],seat=seat)["messages"][len(before):]
        for level in ["31","32"]:
            assert any(kind == "盘面" and any(payload[i:i+3] == ["槽","=",level]
                       for i in range(len(payload)-2)) for kind,payload in suffix)
    print(count,"人第二日 4 不安，发现强制 30→31，目击者死 31→32，四席全见两次实际增量", flush=True)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("exe", nargs="?", type=Path, default=ROOT / ".lake/build/bin/algebra.exe")
    with independent(parser.parse_args().exe.resolve()) as call:
        denials = [protects(call,ordinary) for ordinary in (True,False)]
        assert all(denials[0][i] == denials[1][i] for i in H)
        forced = exercise(call, 6)
        ordinary = exercise(call, 6, True)
        assert all(forced[i] == ordinary[i] for i in H) and forced["J"] != ordinary["J"]
        exercise(call, 7)
        exercise(call, 12)
        exercise(call, 12, True)
        between(call)
        for n in (7,12):
            wizard(call,n)
            compulsory(call,n)


if __name__ == "__main__":
    main()
