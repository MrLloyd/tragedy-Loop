"""从根目录运行，所有构建和日志只写入本次临时目录。"""
import json
import os
import shutil
import subprocess as sp
import sys
import tempfile
from pathlib import Path
from hooks import fields, instrument

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "edge-bench"))
from append_probe import b, cpu_ns, controls, reference, sha, check, NEW

build = Path(".lake/build")
exe = build / "bin/protagonist.exe"


def run(*args):
    sp.run(args, check=True)


def link():
    rsp = exe.with_suffix(".exe.rsp").read_text().splitlines()
    for name in ("StepReuse", "StepTraversal", "Protocol"):
        src = (build / "ir/Protagonist" / (name+".c")).read_text()
        Path(name+".c").write_text(instrument(name, src))
        idx, = [i for i, line in enumerate(rsp) if "Protagonist" in line and name+".c.o" in line]
        rsp[idx] = name+".c"
    Path("count.rsp").write_text("\n".join(rsp)+"\n")
    run("leanc","-O2","-o","count.exe","@count.rsp")

def decode(data):
    import struct
    check(all(65 <= x < 81 for x in data), "仪表额外输出")
    raw = bytes((a-65)*16+c-65 for a,c in zip(data[::2], data[1::2], strict=True))
    rows = []
    for freq, *nums in struct.iter_unpack("<"+"Q"*(1+3*len(fields)), raw):
        it = iter(nums)
        row = {}
        for kind in ("norm","exec","other"):
            values = {k:next(it) for k in fields}
            row[kind] = {k.replace("Ticks","Ms"):round(v*1000/freq,4) if k.endswith("Ticks") else v
                         for k,v in values.items() if v}
        rows.append(row)
    check(rows[0] == dict(norm={},exec={},other={}), "预热出现单步")
    return rows[1:]


def sample(program, case):
    import threading
    rows = []
    queries = controls()[case]
    answers = reference()[case]["lines"]
    with open("meter.bin","w+b") as log, sp.Popen([Path(program).resolve()], stdin=-1, stdout=-1, stderr=log) as p:
        timer = threading.Timer(240, p.kill)
        timer.start()
        try:
            def send(q):
                p.stdin.write(q)
                p.stdin.flush()
                return p.stdout.readline()
            check(json.loads(send(b"{}\n"))["status"]=="invalid", "预热")
            for q,ans in zip(queries, answers, strict=True):
                cpu = cpu_ns(p)
                start = b.clock()
                line = send(q)
                elapsed = b.clock()-start
                cpu = cpu_ns(p)-cpu
                check(line==ans.encode(), "响应不一致")
                rows.append(dict(cpuMs=cpu/1e6,wallMs=round(elapsed/1e6,4),
                                 peak=b.peak(b.H(int(p._handle))),request=sha(q),response=sha(line)))
            p.stdin.close()
            check(p.wait()==0,"子进程异常")
        finally:
            timer.cancel()
            if p.poll() is None:
                p.kill()
        log.seek(0)
        data = log.read()
        if program != exe:
            for row,cost in zip(rows,decode(data),strict=True):
                row.update(cost)
        else:
            check(not data,"候选异常")
    return rows


def link_tickets():
    for name in ("Tickets.lean","Heap.c"):
        shutil.copy(HERE/name, name)
    run("lake","-f","protagonist.toml","env","lean","-c","Tickets.c","Tickets.lean")
    lines = exe.with_suffix(".exe.rsp").read_text().splitlines()
    check("Main.c.o" in lines[0],"主对象")
    Path("tickets.rsp").write_text("\n".join(lines[1:])+"\n")
    run("leanc","-O2","-o","tickets.exe","Tickets.c","Heap.c","@tickets.rsp")


def tickets(case):
    data = b"".join(controls()[case])
    p = sp.run([Path("tickets.exe").resolve()],input=data,capture_output=True,timeout=300)
    check(p.returncode==0 and p.stdout=="".join(reference()[case]["lines"]).encode(),"票或原森林复核失败")
    return p.stderr.decode().splitlines()


def summarize(lines, rows):
    from collections import Counter
    hist = {op: {name:Counter() for name in ("depth","point","hash")} for op in ("norm","exec")}
    pages = []
    result = {"pages":pages}
    for line in lines:
        kind, *args = line.split()
        if kind == "page":
            version,turn,consumed,base,delta,newest,saved = map(int,args)
            i = len(pages)
            code = "A" if version==2 else "PFU"[i%3]
            pos = 0 if code=="A" else i
            page = dict(source=code,position=pos,version=version,turn=turn,consumed=consumed,
                        base=base,delta=delta,newest=newest,saved=saved,paths=0,maxPath=0)
            for op in hist:
                page[op] = dict(miss=0,hits={})
            pages.append(page)
        elif kind == "ticket":
            src,at,op,miss,first,length,h,point,key = args
            check(src==code and int(at)==pos,"票位置")
            length = int(length)
            page["paths"] += length
            page["maxPath"] = max(page["maxPath"],length)
            if miss=="true":
                page[op]["miss"]+=1
                # 只统计 c0 同计划及 c1 的新版本。h 是原串与日志长度的散列。
                if len(rows)==14 or code=="A":
                    hist[op]["depth"][h]+=1
                    hist[op]["point"][h,point]+=1
                    hist[op]["hash"][key]+=1
            else:
                hits = page[op]["hits"]
                origin = pages[int(first)]["source"]+first
                hits[origin] = hits.get(origin,0)+1
        elif kind=="forest":
            result[kind] = dict(zip(("budget","steps","cuts","states","ns"),map(int,args),strict=True))
        elif kind=="heap":
            result[kind] = dict(zip(("bare","exec","norm","keys","addresses","rest"),map(int,args),strict=True))
        else:
            raise ValueError("未知仪表")
    result["bins"] = {op:{k:{str(size):n for size,n in sorted(Counter(v.values()).items())} for k,v in group.items()}
                      for op,group in hist.items()}
    return result


def pairs(hist):
    return sum(int(k)*(int(k)-1)//2*v for k,v in hist.items())


def baseline_counts(r):
    # 只读原链两份控制流，不运行会改写旧 TSV 的 main。
    from collections import Counter, defaultdict
    import summarize
    stats, pairs_old, pairs_new = defaultdict(Counter), Counter(), Counter()
    digests = ["89ba3879a5edbdf0a972663ab1d940d3b88a6d0fc5fb0cf5a420c67f45900ff6",
               "bd9bdf4c4cd515de75279791735ddeab0cabe411e8184037aede1e2e80bcbafe"]
    for record,digest,group in zip(summarize.read("control.json"),digests,r["audit"],strict=True):
        check(summarize.analyze(record,stats,pairs_old,[])[-1]==digest,"原链事件摘要")
        tag = record["tag"]
        for src in "PFUA":
            pages = [p for p in group["pages"] if p["source"]==src]
            for op,fn in (("norm","normalize"),("exec","execute")):
                c = stats[tag,src,fn]
                calls = sum(p[op]["miss"] for p in pages)
                hits = sum(sum(p[op]["hits"].values()) for p in pages)
                check((calls+hits,hits)==(c["请求"],c["重复"]),"原链工作量")
                for p in pages:
                    for origin,n in p[op]["hits"].items():
                        check(origin[0] in "PF" and int(origin[1:]) < p["position"] and
                              group["pages"][int(origin[1:])]["source"]==origin[0],"首票位置")
                        pairs_new[tag,origin[0],src,fn]+=n
    check({k:v for k,v in pairs_old.items() if k[-1] in ("normalize","execute")}==pairs_new,
          "跨来源复用不符")


def verify(r):
    check(r["candidate"]==NEW,"候选摘要")
    for i, (qs, ref, plain, meter, audit) in enumerate(zip(controls(),reference(),r["plain"],r["meter"],r["audit"],strict=True)):
        delta = newest = 0
        for j,(q,line,x,y,z) in enumerate(zip(qs,ref["lines"],plain,meter,audit["pages"],strict=True)):
            for m in (x,y):
                check(m["request"]==sha(q) and m["response"]==sha(line.encode())
                      and m["peak"]>0 and m["wallMs"]>0 and m["cpuMs"]>=0,"协议或记录")
            a = i==j==1
            if a:
                delta = newest = 0
            check((z["version"],z["turn"],z["consumed"],z["base"],z["source"],z["position"])==
                  ((2,0,1,0,"A",0) if a else (1,j+1,0,0,"PFU"[j%3],j)),"调度")
            for op in ("norm","exec"):
                count = z[op]["miss"] + sum(z[op]["hits"].values())
                check(count==y[op].get("requests",0) and z[op]["miss"]==y[op].get("calls",0),"实调")
                delta += z[op]["miss"]
                newest += count
            check((delta,newest)==(z["delta"],z["newest"]),"表或回执")
            check(not y["other"].get("forest") and not y["other"].get("search"),"规格闭包")
        for op,h in audit["bins"].items():
            expected = sum(z[op]["miss"] for z in audit["pages"][i:])
            for dist in h.values():
                check(sum(int(k)*v for k,v in dist.items())==expected,"桶数")
            if i:
                m = meter[-1][op]
                check(m["requests"]==m["calls"] and pairs(h["hash"])<=m["getEq"]==m["putEq"],"碰撞")
        if i:
            check(audit["forest"]["steps"]==meter[-1]["exec"]["calls"]==6488 and
                  audit["forest"]["states"]==audit["pages"][-1]["saved"],"原森林")
    baseline_counts(r)
    print("两组 16 行摘要、调度、回执、实调、桶分布与原森林记录核对通过")


def collect(r, traces):
    r["candidate"] = sha(exe.read_bytes())
    r["instruments"] = {n:sha(Path(n).read_bytes()) for n in ("count.exe","tickets.exe")}
    r["audit"] = [summarize(t,m) for t,m in zip(traces,r["meter"],strict=True)]
    verify(r)
    return r


def measure():
    root = b.LEAN
    with tempfile.TemporaryDirectory(dir=HERE,prefix="run-") as folder:
        before = Path.cwd()
        try:
            os.chdir(folder)
            os.environ["TMP"] = os.environ["TEMP"] = folder
            for name in ("Calculus","Space","Finite","Rules","Protagonist"):
                shutil.copytree(root/name,name,ignore=lambda _,xs:[x for x in xs if not x.endswith(".lean") and not (Path(_)/x).is_dir()])
            for name in ("protagonist.toml","lake-manifest.json","lean-toolchain"):
                shutil.copy(root/name,name)
            run("lake","-f","protagonist.toml","build","protagonist")
            check(sha(exe.read_bytes())==NEW,"候选摘要变化，停止采样")
            link()
            link_tickets()
            r = {k:[sample(p,i) for i in range(2)] for k,p in (("plain",exe),("meter","count.exe"))}
            return collect(r,[tickets(i) for i in range(2)])
        finally:
            os.chdir(before)


if __name__=="__main__":
    data = (HERE/"evidence.json").read_bytes()
    check(sha(data.replace(b"\r\n",b"\n"))=="8478ab2bee2da6eff27e1ed3a6d21075647acfec51ec9158f61289737c9a3a89","记录变动")
    frozen = json.loads(data)
    verify(frozen)
    if sys.argv[1:]==["--run"]:
        fresh = measure()
        for a,c in zip(frozen["audit"],fresh["audit"],strict=True):
            check(a["pages"]==c["pages"] and a["bins"]==c["bins"],"票或碰撞变化")
        for old,new in zip(frozen["meter"],fresh["meter"],strict=True):
            for a,c in zip(old,new,strict=True):
                for op in ("norm","exec","other"):
                    counts = lambda row:{k:v for k,v in row[op].items() if not k.endswith("Ms")}
                    check(counts(a)==counts(c),"计数变化")
        print(json.dumps(fresh,ensure_ascii=False,indent=2))
    else:
        check(len(sys.argv)==1,"仅支持 --run")

