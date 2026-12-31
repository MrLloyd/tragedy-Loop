"""第六步协议的逐请求独立正确性诊断。旧脚本和旧门槛单独执行并保留。"""
import argparse
from contextlib import contextmanager, redirect_stdout
from io import StringIO
import json
from pathlib import Path
import subprocess
import sys
from threading import Timer

from ReviewFault import HERE,ROOT,EXE,sha,require

sys.path.insert(0,str(HERE.parent))
import history_protocol
from protocol import digest


def observe(origin,output):
    files=[EXE,origin,Path(__file__),HERE.parent/"protocol.py",
           HERE.parent/"history_protocol.py",HERE.parent/"fixtures/same.json",
           HERE.parent/"example.jsonl",ROOT/"tests/configs.json"]
    before={f.name:sha(f) for f in files}
    require(before[origin.name]=="931c8fd1c8f11c7343ee024d41d5c6e35feb13c9b4d17411b91776fe335bf5fe",
            "正式正向散列不符")
    runs=[]
    def report(row):
        print(json.dumps(row,ensure_ascii=False,separators=(",",":")),file=output,flush=True)
    report(dict(files=before,watchdog=900,release=False))

    @contextmanager
    def separate(exe,cwd,env,*,oracle=False):
        require(exe==(origin if oracle else EXE),exe)
        runs.append(oracle)
        branch=len(runs)
        with subprocess.Popen([exe],cwd=cwd,env=env,stdin=subprocess.PIPE,stdout=subprocess.PIPE,
                              encoding="utf8") as p:
            def call(req):
                wire=req if isinstance(req,str) else json.dumps(req,ensure_ascii=False)
                require("\n" not in wire and "\r" not in wire,"多行输入")
                info=dict(branch=branch,origin=oracle,request=digest(req),op=req["op"],
                          audience=req.get("audience"),mode=req.get("mode"),work=req.get("work"))
                timer=Timer(900,p.kill)
                timer.start()
                try:
                    print(wire,file=p.stdin,flush=True)
                    line=p.stdout.readline()
                finally:
                    timer.cancel()
                if not line:
                    report(dict(**info,noLine=True))
                    raise RuntimeError("诊断未收到输出")
                reply=json.loads(line)
                if oracle:
                    require(set(reply)=={"ok"},reply)
                    report(dict(**info,reply=digest(reply)))
                    return reply["ok"]
                status=reply["status"]
                require(status in ("partial","contradiction","invalid","outOfScope","failed","recorded"),status)
                require(not set(reply).intersection(("state","log","labels","replay","config","views")),
                        "回复包含内部数据")
                results=reply.get("results",[])
                require(reply.get("complete") is False if status=="partial" else not results,status)
                report(dict(**info,reply=digest(reply),status=status,version=reply.get("version"),
                            temporary=reply.get("temporary"),count=len(results),
                            results=digest(results),boundary=reply.get("boundary")))
                return reply
            try:
                yield call
            finally:
                p.stdin.close()
            require(p.wait(timeout=10)==0,exe)
    client=history_protocol.client
    progress=StringIO()
    try:
        history_protocol.client=separate
        with redirect_stdout(progress):
            history_protocol.run(origin)
        require(before=={f.name:sha(f) for f in files},"诊断期间文件变化")
    except BaseException as e:
        report(dict(passed=False,error=type(e).__name__,completed=progress.getvalue().splitlines()))
        raise
    finally:
        history_protocol.client=client
    report(dict(passed=True,completed=progress.getvalue().splitlines()))


if __name__=="__main__":
    require(__debug__,"需保留断言")
    parser=argparse.ArgumentParser()
    parser.add_argument("--forward",required=True,type=Path)
    parser.add_argument("--out",required=True,type=Path)
    args=parser.parse_args()
    with args.out.open("x",encoding="utf8") as out:
        observe(args.forward.resolve(),out)
