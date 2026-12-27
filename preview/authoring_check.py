"""在仓库根目录执行 python -B preview/authoring_check.py [统一表达程序路径]。"""
import hashlib
import json
from pathlib import Path
import subprocess
import sys

from authoring import catalog, config, demo, edit_draft, slots

LEAN = Path(__file__).resolve().parents[1] / "lean"


def check(call):
    table = catalog()
    fs = table["modules"]["FS"]["sample"]
    fs["sec"]["y"] = "FS.R2"
    draft = edit_draft(dict(action="distribute", data=fs))
    assert fs["sec"]["roles"]["女学生"] == "平民"
    assert sorted(draft["sec"]["roles"].values()) == sorted(["亲友","传谣人","关键人物","邪教徒"])
    assert call("validate",config=config(draft))
    call("initialize",config=config(draft))
    assert edit_draft(dict(action="person",index=0,data=draft))["sec"]["roster"] == fs["sec"]["roster"][1:]
    print("FS.R2 + FS.R5 分配、验证、初始化与移除角色通过")
    assert ["暴徒",[["FS.R5",2]],2] in slots("FS",["FS.R2","FS.R5"],dict(b=2))
    records = json.loads((LEAN/"audit/isolated.json").read_text("utf8"))["cases"][:17]
    modules = catalog()["modules"]
    checked = set()
    for source in records:
        m,d,_ = source["case"]
        if d == 0:
            continue
        sample = modules[m]["sample"]
        c = config(sample)
        assert c == source["config"] and demo(m) == source["inputs"]
        x = c["x"]
        assert slots(m,[c["y"],*x],c["extra"]) == slots(m,[c["y"],*reversed(x)],c["extra"])
        assert call("validate",config=c)
        start = call("initialize",config=c)["id"]
        expanded = call("expand",id=start,labels=demo(m))
        assert [x for x in expanded["labels"] if x != "auto"] == source["inputs"]
        winner = call("outcome",id=expanded["result"]["id"])
        assert winner == source["result"]["finish"]["who"], (m,winner)
        print(m,len(expanded["labels"]),"步，胜者",winner)
        checked.add(m)
    assert len(checked) == 9 and checked == modules.keys()


def main():
    exe = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else LEAN/".lake/build/bin/forward.exe"
    with exe.open("rb") as file:
        print("SHA256",hashlib.file_digest(file,"sha256").hexdigest())
    with subprocess.Popen([exe],stdin=subprocess.PIPE,stdout=subprocess.PIPE,encoding="utf8") as proc:
        def call(op, **params):
            proc.stdin.write(json.dumps(dict(op=op,**params),ensure_ascii=False) + "\n")
            proc.stdin.flush()
            result = json.loads(proc.stdout.readline())
            if "error" in result:
                raise ValueError((op,result))
            return result["ok"]
        try:
            check(call)
        finally:
            proc.stdin.close()


if __name__ == "__main__":
    main()
