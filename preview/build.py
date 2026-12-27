"""从根目录构建可离线解压的两个测试入口，不打包旧规则或审阅脚本。"""
from pathlib import Path
import json
import hashlib
from zipfile import ZipFile, ZIP_DEFLATED

root = Path(__file__).resolve().parents[1]
exe = root / "lean/.lake/build/bin/forward.exe"
lock = root / "lean/audit/algebra/release.json"
files = [exe, exe.with_name("status.exe"), lock, root/"启动测试台.cmd", root/"启动分席房间.cmd",root/"惨剧轮回测试台.html"]
files += [root/"preview"/name for name in (
    "__init__.py","adapter.py","authoring.py","authoring.json","native.py","views.py",
    "room.py","solo.py","分席说明.md")]
files += [root/"test-ui"/name for name in ("index.html","room.js","editor.js")]

if __name__=="__main__":
    with exe.open("rb") as f:
        if hashlib.file_digest(f,"sha256").hexdigest()!=json.loads(lock.read_bytes())["程序"]["forward"]:
            raise SystemExit("正式程序与验收摘要不一致")
    target = root/"惨剧轮回分席房间.zip"
    with ZipFile(target,"w",compression=ZIP_DEFLATED) as z:
        for f in files:
            z.write(f,f.relative_to(root))
    with ZipFile(target) as z:
        if z.testzip():
            raise SystemExit("打包校验失败")
    print(target,len(files),"个文件")

