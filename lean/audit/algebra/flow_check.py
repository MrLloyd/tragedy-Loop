"""隔离比较旧程序与新语义的九份固定入口。只作交叉回归，绝不用作预期生成器。"""
import json
import subprocess
from pathlib import Path

def main():
    p = subprocess.run(["lake","env","lean","--run","tests/Flow.lean"],capture_output=True,check=True)
    results=[json.loads(row) for row in p.stdout.splitlines()]
    cfgs=json.loads(Path("tests/configs.json").read_bytes())
    for cfg, actual in zip(cfgs,results,strict=True):
        code=cfg["m"]
        raw=Path("tests/"+("LL" if code=="LL" else "FS")+".jsonl").read_text("utf8").splitlines()[1]
        inp=[{"op":"initialize","config":cfg},json.loads(raw.replace("单","表") if code=="AHR" else raw)]
        inp.extend({"op":"observe","id":1,"seat":s} for s in ["J","0","1","2"])
        inp.append({"op":"outcome","id":1})
        out=subprocess.check_output([".lake/build/bin/forward.exe"],input="".join(json.dumps(r,ensure_ascii=False)+"\n" for r in inp).encode("utf8"))
        old=[json.loads(r)["ok"] for r in out.splitlines()]
        for i,(u,v) in enumerate(zip(old[2:6],actual["views"],strict=True)):
            for k in ("messages","initial"):
                if u[k]!=v[k]:
                    if k=="initial":
                        print(code,i,[(f,u[k][f],v[k].get(f)) for f in u[k] if u[k][f]!=v[k].get(f)])
                    else:
                        print(code,i,u[k],v[k])
                    raise ValueError(k)
        assert actual["m"]==code and actual["winner"]==old[6]
        print(code,len(inp[1]["labels"]),"步，初见、四席消息和结果一致")
if __name__=="__main__":
    main()
