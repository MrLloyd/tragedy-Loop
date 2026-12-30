"""随机剧本和分支测试。所有截止、换路及记录只发生在验收进程。"""
import argparse
from collections import Counter
from copy import deepcopy
import ctypes
from datetime import datetime
import json
from pathlib import Path
import random
import subprocess
import sys
import threading
import time

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import protocol
import random_latency as gen
from bench import Memory
from clean import sha

EXE = gen.BIN / "protagonist.exe"
FORWARD = gen.BIN / "forward.exe"
LIMIT = 5

def walk(c, rng, seat, length, previous):
    with protocol.client(FORWARD, gen.LEAN, None, oracle=True) as call:
        h = call(dict(op="initialize", config=c))["id"]
        labels = protocol.kickoff(c, "".join(rng.sample("ABC",3)))
        leader = rng.choice([i for i in range(3) if i != previous])
        labels[0]["pick"]["arg"]["leader"]["i"] = leader
        h = call(dict(op="replay", id=h, labels=labels))["id"]
        queries = []
        for i in range(length+1):
            if i in (0, 8, length):
                g = call(dict(op="observeGrouped", id=h, audience=seat, authorized=seat=="joint"))
                q = protocol.request(g["views"],seat) if seat=="joint" else dict(
                    op="open", audience=seat, views=g["views"])
                queries.append(dict(q, choiceGroups=g["choiceGroups"], work=1))
            if i == length:
                break
            menu = call(dict(op="domain", id=h))
            if "hands" in menu:
                size = len(menu["hands"])*len(menu["positions"])
                label, = call(dict(op="page", id=h, offset=rng.randrange(size), size=1))
            elif menu.get("labels"):
                label = rng.choice(menu["labels"])
            else:
                break
            h = call(dict(op="step", id=h, label=label))["id"]
            labels.append(label)
    return leader, labels, queries

def solve(p,q):
    wire = (json.dumps(q,ensure_ascii=False)+"\n").encode()
    expired = threading.Event()
    def stop():
        expired.set()
        p.kill()
    timer = threading.Timer(LIMIT,stop)
    start = time.perf_counter()
    timer.start()
    try:
        p.stdin.write(wire)
        p.stdin.flush()
        line = p.stdout.readline()
    except OSError:
        line = b""
    finally:
        elapsed = time.perf_counter()-start
        timer.cancel()
        timer.join()
    row = dict(ms=round(elapsed*1000,3),work=q["work"],op=q["op"])
    if expired.is_set() or elapsed>=LIMIT:
        p.kill()
        return dict(row,status="timeout")
    if not line:
        return dict(row,status="process_error")
    r = json.loads(line)
    m = Memory()
    m.cb = ctypes.sizeof(m)
    if ctypes.WinDLL("psapi").GetProcessMemoryInfo(ctypes.c_void_p(int(p._handle)),ctypes.byref(m),m.cb):
        row["peakBytes"] = m.peak
    keys = sorted(protocol.digest(x["key"]) for x in r["results"])
    status = r["status"]
    if status=="partial":
        assert r["complete"] is False and len(keys)==len(set(keys))
        status = "hit" if keys else "pending"
    return dict(row,status=status,version=r.get("version"),keys=keys,reason=r.get("reason"))

def main():
    if not __debug__:
        raise RuntimeError("需要开启断言")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--seed",type=int,default=301264)
    parser.add_argument("--rounds",type=int,default=1)
    parser.add_argument("--paths",type=int,default=2)
    args = parser.parse_args()
    if min(args.rounds,args.paths)<1:
        parser.error("轮数和路径数必须为正")
    rng = random.Random(args.seed)
    configs = json.loads((gen.LEAN/"tests/configs.json").read_bytes())
    used = []
    dest = HERE/("trials-"+datetime.now().strftime("%Y%m%d-%H%M%S")+".jsonl")
    print(dest,flush=True)
    counts = Counter()
    with dest.open("x",encoding="utf8",newline="\n") as log:
        def save(**data):
            print(json.dumps(data,ensure_ascii=False,separators=(",",":")),file=log,flush=True)
        save(event="start",options=vars(args),limit=LIMIT,exe=sha(EXE),forward=sha(FORWARD),script=sha(Path(__file__)))
        for cycle in range(args.rounds):
            rng.shuffle(configs)
            for i,base in enumerate(configs):
                c = gen.sample(base,rng,False,used,0)["config"]
                previous = None
                for j in range(args.paths):
                    case = f"{cycle+1}/{c['m']}/{j+1}"
                    seat = ["0","1","2","joint"][(i+j+cycle)%4]
                    previous, labels, qs = walk(c,rng,seat,rng.randint(22,43),previous)
                    if j%2 and len(qs)==3:
                        qs[-1]["work"]=128
                    save(event="path",case=case,seat=seat,config=c,labels=labels,queries=qs)
                    aborted = False
                    pairs = {}
                    for mode in (["fresh","inc"] if (i+j)%2 else ["inc","fresh"]):
                        with subprocess.Popen([EXE],stdin=subprocess.PIPE,stdout=subprocess.PIPE) as p:
                            for n,q in enumerate(qs):
                                if mode=="inc" and n:
                                    q = dict(q,op="append",version=n)
                                row = solve(p,q)
                                save(event="solve",case=case,mode=mode,stage=n,**row)
                                counts[row["status"]]+=1
                                if row["status"] not in ("hit","pending"):
                                    aborted = True
                                    break
                                assert row["version"]==n+1
                                if n in pairs:
                                    save(event="pair",case=case,stage=n,equal=pairs[n]==row["keys"])
                                pairs[n]=row["keys"]
                        if aborted:
                            break
                    print(case,seat,len(labels),row["status"],row["ms"],flush=True)
        for kind in ["contradiction","invalid"]:
            with protocol.client(FORWARD,gen.LEAN,None,oracle=True) as call:
                views = protocol.read_views(call,c,protocol.kickoff(c))
            q = protocol.request(deepcopy(views),"joint")
            if kind=="contradiction":
                q["views"][1]["initial"]["loops"]+=1
            else:
                q["authorized"]=False
            with subprocess.Popen([EXE],stdin=subprocess.PIPE,stdout=subprocess.PIPE) as p:
                row = solve(p,q)
            save(event="negative",expected=kind,query=q,**row)
            if row["status"] not in (kind,"timeout"):
                raise RuntimeError(row)
        save(event="end",counts=counts)
        print(counts)

if __name__=="__main__":
    main()
