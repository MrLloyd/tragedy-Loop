"""外部控制器。临时目录内仅有被测原生程序。"""
import hashlib,json,os,shutil,sys,tempfile
from pathlib import Path
from Routes import Client,run,paths

def digest(x):
    return hashlib.sha256(json.dumps(x,sort_keys=True,ensure_ascii=False,separators=(",",":")).encode()).hexdigest()

def novel(app):
    configs=json.loads(Path("tests/configs.json").read_text("utf8"))
    c=dict(configs[1],title="多日转校生",loops=3,days=3,talk=1,d=0,extra=dict(day=2))
    c["roster"]=c["roster"]+[dict(name="转校生",role=dict(front="平民",back=None),origin="学校",sources=[])]
    start=i=app.call("initialize",config=c)["id"]
    ls=[]
    while True:
        children=app.call("successors",id=i,offset=0,size=1)
        if not children:break
        child=children[0]
        label=child["entry"]["label"]
        assert [label]==app.call("page",id=i,offset=0,size=1)
        ls.append(label)
        i=child["id"]
    end=app.call("state",id=i)
    assert app.call("outcome",id=i)
    assert any(e["after"]["day"]==2 and "转校生" in dict(e["after"]["board"]["loc"]) for e in end["log"])
    replay=app.call("replay",id=start,labels=ls)["id"]
    auto=app.call("expand",id=start,labels=[l for l in ls if l!="auto"])
    assert ls==auto["labels"]
    for v in (replay,auto["result"]["id"]):
        assert end==app.call("state",id=v)
        assert app.call("outcome",id=i)==app.call("outcome",id=v)
        for seat in ["J","0","1","2"]:
            assert app.call("observe",id=i,seat=seat)==app.call("observe",id=v,seat=seat)
    return c,ls,end["log"],[]

def main():
    binary=Path(".lake/build/bin/forward.exe")
    sha=hashlib.sha256(binary.read_bytes()).hexdigest()
    cases=[]
    with tempfile.TemporaryDirectory(dir=".",prefix="standalone-") as work:
        folder=Path(work).resolve()
        exe=folder/binary.name
        shutil.copyfile(binary,exe)
        env={k:os.environ[k] for k in ("SYSTEMROOT","WINDIR","TEMP","TMP") if k in os.environ}
        env.update(PATH="")
        app=Client(exe,env)
        try:
            for k in [*paths(),("FS",0,False,True),None]:
                c,ls,entries,_=novel(app) if k is None else run(app,*k)
                assert entries[-1]["after"]["phase"]=="终局"
                cases.append(dict(case=k or "新增转校生",config=c,inputs=[l for l in ls if l!="auto"],
                    result=entries[-1]["after"]["pc"],steps=len(ls),logSHA256=digest(entries)))
        finally:
            app.p.stdin.close()
            assert app.p.wait(timeout=10)==0
        assert list(folder.iterdir())==[exe]
    assert not folder.exists()
    out=Path("audit/isolated.json")
    report=json.dumps(dict(binarySHA256=sha,cases=cases),ensure_ascii=False,indent=1)+"\n"
    if "--record" in sys.argv:out.write_text(report,"utf8")
    assert out.read_text("utf8")==report
    print(sha,len(cases),"条，已核对并清理隔离目录")

if __name__=="__main__":main()
