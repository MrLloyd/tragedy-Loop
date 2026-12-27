"""只改动此次创建的隔离副本。"""
from pathlib import Path
import tempfile
import shutil
import subprocess
import sys
from check import BASE, read_bindings, command


def reject(why,call):
    try:
        call()
    except ValueError as e:
        if why in str(e):
            print("按预期拒绝", why)
            return
        raise
    raise AssertionError(why)


def main():
    text=(BASE/"bindings.tsv").read_text("utf8")
    reject("重复键",lambda:read_bindings(text+text))
    reject("重复声明",lambda:read_bindings(text+"other\tForward.compatible\thandle\t-\n"))
    with tempfile.TemporaryDirectory(dir=".",prefix="negative-") as tmp:
        d=Path(tmp)
        for f in ("lean-toolchain","lakefile.toml","lake-manifest.json","Model.lean","Proof.lean","Main.lean","Adapter.lean"):
            shutil.copy(f,d)
        for f in ("Model","Proof"):
            shutil.copytree(f,d/f)
        (d/"audit").mkdir()
        for f in ("Export.lean","Acceptance.lean","branches.tsv","review.json","bindings.tsv","requirements.tsv","projections.tsv","instances.tsv"):
            shutil.copy(BASE/f,d/"audit")
        def change(path,a,b):
            s=Path(path).read_text("utf8")
            assert s.count(a)==1
            (d/path).write_text(s.replace(a,b),"utf8")
        def check():
            p=subprocess.run([sys.executable,"-B",str((BASE/"check.py").resolve())],cwd=d,
                             capture_output=True,encoding="utf8")
            if p.returncode:
                raise ValueError(p.stdout+p.stderr)
        def build():
            p=subprocess.run(["lake","build"],cwd=d,capture_output=True,encoding="utf8")
            if p.returncode:
                raise RuntimeError(p.stdout+p.stderr)
        build()
        check()
        # 必须直接检查变异后的文件，不能复用未经变异的 olean。
        def reject_source(path,old,new,why,expected):
            change(path,old,new)
            p=subprocess.run(["lake","env","lean",path],cwd=d,capture_output=True,encoding="utf8")
            assert p.returncode and expected in p.stdout, p.stdout[-800:]
            print("按预期拒绝",why)
            shutil.copy(path,d/"Model")
        reject_source("Model/Incidents.lean",'  | .«空» => return []','',
                      "缺失事件效果段","missing cases")
        reject_source("Model/Round.lean",'| .openingMenu => return openingMenu c p n',
                      '| .openingMenu => return Instruction.terminal',"轮内直接返回终局","type mismatch")
        (d/"audit/bindings.tsv").write_text(text.replace("Forward.fsI6\tForward.forcedKiller","TMP")
          .replace("Forward.plusI9\tForward.forcedKiller","Forward.fsI6\tForward.forcedKiller")
          .replace("TMP","Forward.plusI9\tForward.forcedKiller"),"utf8")
        reject("绑定/BTX+.I9",check)
        shutil.copy(BASE/"bindings.tsv",d/"audit")
        change("Model/Engine.lean","end Forward","def untracked (x : Nat) := x + 1\nend Forward")
        build()
        reject("未登记声明",check)
        shutil.copy("Model/Engine.lean",d/"Model")
        change("Main.lean","def handle","def substitute := step\n\ndef handle")
        p=d/"Main.lean"
        p.write_text(p.read_text("utf8").replace("(← step s l)","(← substitute s l)"),"utf8")
        build()
        sample=Path("tests/FS.jsonl").read_text("utf8").splitlines()[0]+"\n"+'{"op":"step","id":0,"label":{"pick":{"group":["0","1","2"],"arg":{"leader":{"i":0}}}}}\n'
        assert command(str(d/".lake/build/bin/forward.exe"),data=sample)==command(".lake/build/bin/forward.exe",data=sample)
        reject("入口 handle",check)
        shutil.copy("Main.lean",d)
        path="Proof/Simultaneous.lean"
        change(path,"(ap : Applied) (i : String)",'(ap : Applied) (i : String) (_onlyJ : i = "J")')
        build()
        reject("声明/Forward.audience_perm",check)
        first,proof=Path(path).read_text("utf8").split("theorem audience_perm")
        (d/path).write_text(first+"theorem audience_perm"+proof.split(":= by")[0]+":= by sorry\nend Forward\n","utf8")
        build()
        reject("sorryAx",check)
        shutil.copy(path,d/"Proof")
        change("Model/Config.lean",'if c.m == "BTX+" && c.extra.t == some a.name then return ⟨"因果残片",none⟩','')
        build()
        reject("声明/Forward.Config.originalRole",check)
        shutil.copy("Model/Config.lean",d/"Model")
        # 把轮前边改为自环，下一次自动补步必须在该边报错，显式重放仍可核对。
        change("Model/Engine.lean","else (discussionStart c p,[])","else (p,[])")
        p=subprocess.run(["lake","build","forward"],cwd=d,capture_output=True,encoding="utf8")
        if p.returncode:
            raise RuntimeError(p.stdout+p.stderr)
        loop=sample+'{"op":"expand","id":1,"labels":[]}\n'
        assert "自动秩未下降" in command(str(d/".lake/build/bin/forward.exe"),data=loop)
        p=subprocess.run(["lake","build","Proof.Descent"],cwd=d,capture_output=True,encoding="utf8")
        assert p.returncode and "Descent.lean" in p.stdout and "error:" in p.stdout, p.stdout[-800:]
        print("按预期拒绝 轮前自动自环，运行和证明均拒绝")
        shutil.copy("Model/Engine.lean",d/"Model")
        # 空选择域与成员判定不再一致，直接要求正式证明重新编译。
        change("Model/Plan.lean","(a::xs).map (.pick g)","[]")
        p=subprocess.run(["lake","build","Proof.Engine"],cwd=d,capture_output=True,encoding="utf8")
        assert p.returncode and "Engine.lean" in p.stdout and "error:" in p.stdout, p.stdout[-800:]
        print("按预期拒绝 空域副本")


if __name__=="__main__":
    main()
