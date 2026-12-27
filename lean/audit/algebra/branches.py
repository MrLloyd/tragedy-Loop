"""在原始输入路径的所有选择点抽取一次改选。按候选证明检查器摘要留档。"""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from hashlib import sha256
import sys,json,subprocess,tempfile,shutil
base=Path("audit/isolated.json")
cases=json.loads(base.read_bytes())["cases"]
def check(index):
    p=subprocess.run([exe,"alternatives",str(index)],capture_output=True)
    if p.returncode:
        result={"failure":(p.stdout+p.stderr).decode()[:600],"index":index}
    else:
        result=json.loads(p.stdout)
        assert result["case"]==cases[index]["case"]
        assert result["steps"]==cases[index]["steps"]
    print(index,result,flush=True)
    return result
if __name__=="__main__":
    with tempfile.TemporaryDirectory(dir=".",prefix="branch-check-") as d:
        exe=Path(d).resolve()/"algebraBranches.exe"
        shutil.copyfile(Path(".lake/build/bin")/exe.name,exe)
        sha=sha256(exe.read_bytes()).hexdigest()
        with ThreadPoolExecutor(max_workers=5) as pool:
            rows=list(pool.map(check,range(len(cases))))
    assert not Path(d).exists()
    result={"checker":sha,"input":sha256(base.read_bytes()).hexdigest(),"cases":rows}
    if "--record" in sys.argv:
        Path("audit/algebra/branches-"+sha[:10]+".json").write_text(json.dumps(result,ensure_ascii=False,indent=1)+"\n","utf8")
    assert not any("failure" in r for r in rows)
    print({k:sum(r[k] for r in rows) for k in ("steps","branches","extra")})

