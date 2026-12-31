"""仅复现本轮独立慢测。全部输入先复制并核对摘要，在隔离进程中执行，不改变原发布检查。"""
import sys,subprocess as sp,json,hashlib,traceback,time,tempfile,shutil,argparse
from pathlib import Path
import ReviewFault as original
from ReviewFault import HERE,ROOT,EXE,sha,require
target="164b067d5d90e899eed23e95eaac8057270806ad795f315a5ed015e3dbd6a3e2"
require(sha(EXE)==target,'initial executable')
start=original.lock()
files=[ROOT/p for p in start]+[HERE/"ScheduleCases.lean",HERE.parent/"fixtures/spent.json"]
files.extend((ROOT/".lake/build/lib/lean").rglob("*.olean"))
raw=sp.run
parser=argparse.ArgumentParser()
parser.add_argument("--record",required=True,type=Path)
parser.add_argument("--out",required=True,type=Path)
arguments=parser.parse_args()
record=arguments.record.resolve()
result=arguments.out.resolve()
require(not record.exists() and not result.exists(), "existing result")
def emit(ob):
    print(ob,flush=True)
    with record.open('a',encoding='utf8') as f:
        print(json.dumps(ob,ensure_ascii=False),file=f)
def observed(*args,**kw):
    t=kw.get("timeout")
    if t not in (180,240):return raw(*args,**kw)
    opts={**kw,"timeout":900}
    name=Path(args[0][0]).name
    when=time.monotonic()
    detail=dict(binary=name,args=args[0][1:],fault=[s for s in kw.get("env",{}) if s.startswith("REVIEW_")],outer=t,watch=900)
    try:
        p=raw(*args,**opts)
        detail.update(seconds=round(time.monotonic()-when,3),exit=p.returncode)
        emit(detail)
        return p
    except BaseException as e:
        detail.update(seconds=round(time.monotonic()-when,3),error=str(type(e)))
        emit(detail)
        raise
with tempfile.TemporaryDirectory(dir=ROOT/".lake") as td:
    snapshot=Path(td)
    for f in files:
        new=snapshot/f.relative_to(ROOT)
        new.parent.mkdir(exist_ok=True,parents=True)
        shutil.copy2(f,new)
        require(sha(f)==sha(new),f"copy mismatch {f}")
    sys.path.insert(0,str(snapshot/"audit/joint/propagation"))
    del sys.modules["ReviewFault"]
    import ReviewFault as rf
    require(rf.lock()==start==original.lock(),"snapshot drift")
    emit(dict(executable=sha(rf.EXE),md=hashlib.sha256(json.dumps(start,sort_keys=True).encode()).hexdigest(),files=len(files),schedule=sha(rf.HERE/"ScheduleCases.lean"),fixture=sha(rf.HERE.parent/"fixtures/spent.json")))
    sp.run=observed
    try:
        try:
            with tempfile.TemporaryDirectory(dir=rf.HERE) as sd:
                binary=rf.link(Path(sd),"ScheduleCases",False)
                sp.run([binary],cwd=rf.ROOT,check=True,timeout=180)
        except Exception:
            traceback.print_exc()
            raise
        sys.argv=["ReviewFault.py","--out",str(result)]
        rf.main()
    finally:sp.run=raw
