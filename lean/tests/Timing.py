from time import perf_counter
from statistics import median
from pathlib import Path
from hashlib import sha256
from Routes import Client
import json,sys

def measure(f):
    start=perf_counter()
    result=f()
    return 1000*(perf_counter()-start),result

def main():
    binary=Path(".lake/build/bin/forward.exe")
    app=Client(binary)
    c=json.loads(Path("tests/configs.json").read_text("utf8"))[0]
    i=app.call("initialize",config=c)["id"]
    for _ in range(50):
        t=app.call("successors",id=i,offset=0,size=1)[0]
        if t["entry"]["after"]["phase"]=="2":break
        i=t["id"]
    node=t["id"]
    assert t["entry"]["after"]["phase"]=="2"
    first=[]
    for _ in range(7):
        ms,child=measure(lambda:app.call("successors",id=node,offset=0,size=1))
        first.append(ms)
    ms,all_labels=measure(lambda:app.call("enabled",id=node))
    assert child[0]["entry"]["label"]==all_labels["labels"][0]
    total=len(all_labels["labels"])
    before=0
    for offset in range(0,total,2048):
        page=app.call("page",id=node,offset=offset,size=2048)
        assert page==all_labels["labels"][offset:offset+2048]
        before+=len(page)
    assert before==total and app.call("page",id=node,offset=total,size=1)==[]
    isolated=json.loads(Path("audit/isolated.json").read_text("utf8"))
    assert isolated["binarySHA256"]==sha256(binary.read_bytes()).hexdigest()
    games=[]
    for item in isolated["cases"]:
        state=app.call("initialize",config=item["config"])["id"]
        elapsed,run=measure(lambda:app.call("expand",id=state,labels=item["inputs"]))
        assert len(run["labels"])==item["steps"]
        games.append(dict(case=item["case"],ms=round(elapsed,3)))
    result=dict(binarySHA256=isolated["binarySHA256"],size=binary.stat().st_size,
                domain=total,firstChildMedianMs=round(median(first),3),allLabelsMs=round(ms,3),games=games)
    print(result["domain"],result["firstChildMedianMs"],result["allLabelsMs"],len(games))
    if "--record" in sys.argv:
        Path("audit/timing.json").write_text(json.dumps(result,ensure_ascii=False,indent=2)+"\n","utf8")
    app.p.stdin.close()
    assert app.p.wait(timeout=10)==0

if __name__=="__main__":main()
