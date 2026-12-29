"""随机合法剧本与路径的首次命中计时，单样本独立进程。"""
import json
import random
import sys
import time
from copy import deepcopy
from pathlib import Path
from subprocess import Popen, PIPE
from threading import Timer
from protocol import kickoff, request
from clean import HERE, LEAN, sha

BIN = LEAN / ".lake/build/bin"
clock = time.perf_counter


def send(p, data):
    p.stdin.write((json.dumps(data, ensure_ascii=False)+"\n").encode())
    p.stdin.flush()
    line = p.stdout.readline()
    if not line:
        raise EOFError
    return json.loads(line)


def sample(base, rng, late, used, depth):
    with Popen([BIN/"forward.exe"], stdin=PIPE, stdout=PIPE) as p:
        def call(op, **args):
            result = send(p, dict(op=op, **args))
            if "ok" not in result:
                raise ValueError(result)
            return result["ok"]
        try:
            for _ in range(150):
                c = deepcopy(base)
                people = c["roster"]
                fields = [(x["role"], x["sources"]) for x in people]
                rng.shuffle(fields)
                for x, pair in zip(people, fields):
                    x["role"], x["sources"] = pair
                c["calendar"][0]["actor"] = rng.choice(people)["name"]
                if c == base or c in used:
                    continue
                result = send(p, dict(op="initialize", config=c))
                if "ok" in result:
                    h = result["ok"]["id"]
                    used.append(c)
                    break
            else:
                raise ValueError(base["m"])
            path = kickoff(c, "".join(rng.sample("ABC",3)))
            path[0]["pick"]["arg"]["leader"]["i"] = rng.randrange(3)
            h = call("replay", id=h, labels=path)["id"]
            if late:
                for _ in range(rng.randint(depth,depth+14)):
                    menu = call("domain", id=h)
                    if "hands" in menu:
                        size = len(menu["hands"])*len(menu["positions"])
                        label, = call("page",id=h,offset=rng.randrange(size),size=1)
                    else:
                        if not menu.get("labels"):
                            break
                        label = rng.choice(menu["labels"])
                    h = call("step",id=h,label=label)["id"]
                    path.append(label)
            a = rng.choice(["0","1","2","joint"])
            g = call("observeGrouped", id=h, audience=a, authorized=a=="joint")
            views = g["views"]
            q = request(views,"joint") if a=="joint" else dict(op="open",work=1,audience=a,views=views)
            q["choiceGroups"] = g["choiceGroups"]
            return dict(module=c["m"], config=c, labels=path, query=q)
        finally:
            p.stdin.close()


def measure(sample):
    q = sample["query"]
    trace = []
    with Popen([BIN/"protagonist.exe"], stdin=PIPE, stdout=PIPE) as p:
        # 无效请求只作进程就绪握手，不建立会话。
        assert send(p,{})["status"]=="invalid"
        start = clock()
        timer = Timer(5,p.kill)
        timer.start()
        try:
            while True:
                i = len(trace)
                op = q if not i else dict(op="more",version=1,work=1)
                offset = clock()-start
                if offset >= 5:
                    break
                try:
                    ans = send(p,op)
                except EOFError:
                    if clock()-start < 4.99:
                        raise
                    break
                elapsed = clock()-start
                trace.append(round(elapsed*1000,3))
                if elapsed >= 5:
                    break
                if ans["status"]!="partial" or ans["results"]:
                    return dict(result="命中" if ans["results"] else ans["status"],
                                ms=elapsed*1000, boundary=ans.get("boundary"), trace=trace)
            return dict(result="超时",ms=(clock()-start)*1000, trace=trace)
        finally:
            timer.cancel()
            if p.poll() is None:
                p.kill()


def main(seed, depth):
    if not __debug__:
        raise RuntimeError("请开启断言")
    release = json.loads((HERE/"release.json").read_bytes())
    assert release["启用"] and sha(BIN/"protagonist.exe")==release["protagonist.exe"]
    assert sha(BIN/"forward.exe")==release["正式正向"]
    configs = json.loads((LEAN/"tests/configs.json").read_bytes())
    rng = random.Random(seed)
    jobs = [(c,late) for c in configs for late in [True,False]]
    rng.shuffle(jobs)
    used = []
    with (HERE/f"random-{seed}.jsonl").open("x",encoding="utf8") as log:
        for number,(c,late) in enumerate(jobs,1):
            s = sample(c,rng,late,used,depth)
            r = measure(s)
            q = s["query"]
            msgs = q["views"][0]["messages"]
            phase = "首盘"
            for k,args in msgs:
                if k=="盘面" and "阶段" in args:
                    phase=args[args.index("阶段")+2]
            i = len(r["trace"])-int(r["result"]!="超时")
            point = ["首命中提示","结构全展开","原串"][i%3]
            row = dict(seed=seed,depth=depth,number=number,program=release["protagonist.exe"],
                       forward=release["正式正向"],phase=phase,slow=r["ms"]>1000,
                       turn=i,page=point,**s,**r)
            print(json.dumps(row,ensure_ascii=False),file=log,flush=True)
            print(number,c["m"],len(s["labels"]),phase,q["audience"],r["result"],round(r["ms"]),i,point,flush=True)


if __name__=="__main__":
    main(int(sys.argv[1]), int(sys.argv[2]) if len(sys.argv)>2 else 24)
