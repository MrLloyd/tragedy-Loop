"""在不接触任何中间状态的情况下，向两个独立原生进程提交相同的制作和外部输入。"""
from pathlib import Path
import hashlib,json,subprocess,sys,time,concurrent.futures,tempfile,shutil,os
from control_binary import legacy
base=Path("audit/isolated.json")
cases=json.loads(base.read_bytes())["cases"]
def digest(x):
    return hashlib.sha256(json.dumps(x,sort_keys=True,ensure_ascii=False,separators=(",",":")).encode()).hexdigest()
def run(exe,case):
    inp=[{"op":"initialize","config":case["config"]},{"op":"expand","id":0,"labels":case["inputs"]},
         {"op":"outcome","id":1},{"op":"state","id":1}]
    inp.extend({"op":"observe","id":1,"seat":i} for i in ["J","0","1","2"])
    lines="".join(json.dumps(r,ensure_ascii=False)+"\n" for r in inp)
    env={k:os.environ[k] for k in ("SYSTEMROOT","WINDIR","TEMP","TMP") if k in os.environ}
    env["PATH"]=""
    out=subprocess.check_output([exe],input=lines.encode(),cwd=exe.parent,env=env)
    values=[json.loads(l) for l in out.splitlines()]
    for row in values:
        if "error" in row:return row
    _,exp,res,state,*views=[row["ok"] for row in values]
    assert exp["labels"]==[e["label"] for e in state["log"]]
    return dict(state=state,views=views,outcome=res)
def detect(one,two):
    if "error" in two:return two["error"]
    for i,(a,b) in enumerate(zip(one["state"]["log"],two["state"]["log"])):
        for k in ["label","messages","phase","loop","day"]:
            x,y=(a[k],b[k]) if k in ("label","messages") else (a["after"][k],b["after"][k])
            if x!=y:return [i,k,x,y,b["after"]["pc"]]
    for k in ("views","outcome"):
        if one[k]!=two[k]:return k
    if len(one["state"]["log"])!=len(two["state"]["log"]):return "length"
def public_batches(old):
    """仅对封存的 21 条路径按 F4 同批公示推导新增标记，保持原消息及其受众。"""
    seats=["J","0","1","2"]
    batches=[]
    hidden=[]
    original={s:[[m["kind"],m["args"]] for e in old["state"]["log"]
                 for m in e["messages"] if s in m["audience"]] for s in seats}
    for index,edge in enumerate(old["state"]["log"]):
        msgs=edge["messages"]
        # WM 医院事故的同批死亡触发关键人物失败。只取消紧随其后的公开重报。
        if (index and any(m["kind"]=="主人公死亡" for m in old["state"]["log"][index-1]["messages"])
                and msgs==[dict(kind="幕后效果",audience=["J"],args=["医生/关键人物/失败"]),
                           dict(kind="失败",audience=seats,args=[])]):
            hidden.append(index)
            msgs.pop()
        kinds=[m["kind"] for m in msgs if m["audience"]==seats and
               m["kind"] in {"盘面","揭示","主人公死亡","失败"}]
        if len(kinds)>1:
            batches.append([index,kinds])
            msgs.insert(0,dict(kind="同时",args=kinds,audience=seats))
    for seat,view in zip(seats,old["views"],strict=True):
        expected=[[m["kind"],m["args"]] for edge in old["state"]["log"]
                  for m in edge["messages"] if seat in m["audience"]]
        assert original[seat]==view["messages"]
        view["messages"]=expected
    return batches,hidden

def compare(i,exe):
    start=time.monotonic()
    case=cases[i]
    old=run(control,case)
    assert digest(old["state"]["log"])==case["logSHA256"],i
    batches,hidden=public_batches(old)
    new=run(exe,case)
    result={"case":case["case"],"baselineSteps":case["steps"],"batches":batches,
            "suppressed":hidden,"issue":detect(old,new)}
    if "error" not in new:
        log=new["state"]["log"]
        result.update(steps=len(log),history=digest(log),views=[a==b for a,b in zip(old["views"],new["views"])],outcome=new["outcome"])
    print(i,case["case"],round(time.monotonic()-start,1),result.get("steps"),result.get("outcome"),str(result["issue"])[:300],flush=True)
    return result
def main():
    global control
    control=legacy()
    binary=Path(".lake/build/bin/algebra.exe")
    subset=[int(i) for i in sys.argv[1:] if i.isdecimal()] or range(len(cases))
    with tempfile.TemporaryDirectory(dir=".",prefix="check-algebra-") as tmp:
        exe=(Path(tmp)/binary.name).resolve()
        shutil.copyfile(binary,exe)
        sha=hashlib.sha256(exe.read_bytes()).hexdigest()
        with concurrent.futures.ThreadPoolExecutor(max_workers=3) as pool:
            rows=list(pool.map(lambda i:compare(i,exe),subset))
        assert list(exe.parent.iterdir())==[exe]
    assert not Path(tmp).exists()
    if "--record" in sys.argv:
        doc=dict(sha256=sha,inputSHA=hashlib.sha256(base.read_bytes()).hexdigest(),cases=rows)
        Path("audit/algebra/paths-"+sha[:10]+".json").write_text(json.dumps(doc,ensure_ascii=False,indent=1)+"\n","utf8")
    assert all(r["issue"] is None for r in rows)
if __name__=="__main__":main()
