"""从 lean 目录运行。正式进程计时，另用相同请求独立插桩。"""
import ctypes, json, random, sys, tempfile, time
from pathlib import Path
from subprocess import Popen, PIPE
from threading import Timer
import trace as t

sys.path.insert(0, str(t.HERE.parent))
import protocol, random_latency
from bench import Memory

seed = 301263
out = t.HERE / "random_compare.json"
forward = t.EXE.with_name("forward.exe")

def generate():
    rng = random.Random(seed)
    configs = json.loads((t.ROOT/"tests/configs.json").read_bytes())
    rng.shuffle(configs)
    used = []
    for i, c in enumerate(configs):
        sample = random_latency.sample(c, rng, True, used, 23)
        a = ["0","1","2","joint"][i%4]
        labels = sample["labels"]
        start = len(protocol.kickoff(c))
        stops = [start,start+5,start+8,len(labels)]
        queries = []
        with protocol.client(forward,t.ROOT,None,oracle=True) as call:
            h = call(dict(op="initialize",config=sample["config"]))["id"]
            last = 0
            for n in stops:
                h = call(dict(op="replay",id=h,labels=labels[last:n]))["id"]
                last = n
                g = call(dict(op="observeGrouped",id=h,audience=a,authorized=a=="joint"))
                q = protocol.request(g["views"],a) if a=="joint" else dict(op="open",audience=a,views=g["views"])
                queries.append(dict(q,work=1,choiceGroups=g["choiceGroups"]))
        yield dict(module=c["m"],seat=a,stops=stops,config=sample["config"],labels=labels,queries=queries)

def measure(queries, binary=t.EXE):
    rows = []
    with Popen([binary], stdin=PIPE, stdout=PIPE) as p:
        for i,q in enumerate(queries):
            wire = t.wire(q)
            timer = Timer(5,p.kill)
            timer.start()
            try:
                begin = time.perf_counter_ns()
                p.stdin.write(wire)
                p.stdin.flush()
                line = p.stdout.readline()
                log = p.stdout.readline() if binary!=t.EXE and line else None
                ms = (time.perf_counter_ns()-begin)/1e6
            finally:
                timer.cancel()
            if not line or ms>=5000:
                rows.append(dict(ms=ms,status="cut" if ms>=4900 else "error"))
                break
            r = json.loads(line)
            assert r["status"]=="partial" and r["version"]==i+1 and not r["complete"], r.get("status")
            m = Memory()
            m.cb = ctypes.sizeof(m)
            assert ctypes.WinDLL("psapi").GetProcessMemoryInfo(ctypes.c_void_p(int(p._handle)),ctypes.byref(m),m.cb)
            rows.append(dict(ms=ms,peak=m.peak,status=r["status"],keys=[t.sha(t.wire(x["key"])) for x in r["results"]],reply=t.sha(line)))
            if log:
                rows[-1]["trace"]=json.loads(log)
        p.stdin.close()
        p.wait()
    return rows

def main():
    if not __debug__:
        raise ValueError("必须开启断言")
    lock = t.lock()
    results = dict(seed=seed,exe=t.sha(t.EXE.read_bytes()),forward=t.sha(forward.read_bytes()),cases=[])
    with tempfile.TemporaryDirectory() as temp:
        src = Path(temp)/"Flush.lean"
        src.write_text(t.TRACE.read_text("utf8").replace("    mem := next","    (← IO.getStdout).flush\n    mem := next"),encoding="utf8")
        t.TRACE = src
        old = t.HERE
        t.HERE = Path(temp)
        probe, _ = t.build(Path(temp))
        t.HERE = old
        for i,case in enumerate(generate()):
            fresh = case["queries"]
            inc = [fresh[0]]+[dict(q,op="append",version=j) for j,q in enumerate(fresh[1:],1)]
            for name in (["inc","fresh"] if i%2 else ["fresh","inc"]):
                case[name] = measure(inc if name=="inc" else fresh)
                if case[name][-1]["status"]!="partial":
                    break
            else:
                check = measure(inc,probe)
                for j,row in enumerate(check):
                    if row["status"]!="partial":
                        case["probeStop"]=j
                        break
                    assert not t.violations(row["trace"]), row
                    assert row["reply"]==case["inc"][j]["reply"]
                    case["inc"][j]["trace"]=row["trace"]
            results["cases"].append(case)
            out.write_text(json.dumps(results,ensure_ascii=False,indent=1)+"\n",encoding="utf8")
            print(case["module"],case["seat"],[(n,[(round(r["ms"]),len(r.get("keys",[])),r["status"]) for r in case.get(n,[])]) for n in ["inc","fresh"]],flush=True)
    assert lock==t.lock()
    out.write_text(json.dumps(results,ensure_ascii=False,indent=1)+"\n",encoding="utf8")

if __name__=="__main__":
    main()
