"""在 lean 目录的指定构建完成后运行。只写 .lake 临时物，证书输出到标准输出。"""
import ast
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

here = Path(__file__).resolve().parent
root = here.parents[3]
os.chdir(root)
tests = here.parent
build = Path(".lake/build")
exe = build / "bin/protagonist.exe"
os.environ.update(LEAN_NUM_THREADS="2", TMP=str(root / ".lake"), TEMP=str(root / ".lake"))
lean = ["lake", "-f", "protagonist.toml", "env", "lean"]


def require(ok, msg):
    if not ok:
        raise RuntimeError(msg)


def run(*cmd, data=None):
    p = subprocess.run(cmd, input=data, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    out = p.stdout.decode("utf8").replace("\r\n", "\n")
    require(p.returncode == 0, out)
    return out


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def sources():
    base = json.loads((tests / "lock.json").read_bytes())
    prior = (tests / "edge-bench/bench.py").read_text("utf8")
    base.update(ast.literal_eval(re.search(r"(?ms)^CHANGES = (\{.*?^\})", prior)[1]))
    base["Protagonist/StepReuse.lean"] = "7755cbed831d9ca60fa23eff61f379bec306e56b3c2d4fee325396c9d9b430b1"
    source = {p.as_posix(): digest(p) for d in "Protagonist Calculus Space Finite Rules".split()
              for p in Path(d).rglob("*.lean")}
    expected = {k: v for k, v in base.items() if not k.startswith("audit/")}
    source["protagonist.toml"] = digest(Path("protagonist.toml"))
    require(source == expected, sorted(k for k in source.keys() | expected.keys()
                                       if source.get(k) != expected.get(k)))
    print("源码及配置", len(source), hashlib.sha256(json.dumps(source, sort_keys=True).encode()).hexdigest())
    print("候选", digest(exe))
    require(digest(exe) == "8edf66f5b7131a7595deb9fecb9d89b143eb376ecbfaf76179f8aafde56997f7", "候选摘要不同")
    require(digest(exe) != json.loads((tests.parent / "release.json").read_bytes())[exe.name], "发布边界变化")


def protocol():
    # 在spent 三席观察上给第二席补一条回执，测试同列异组、临查同号、录制和中途拒绝。
    views = json.loads((tests.parent / "fixtures/spent.json").read_bytes())["views"]
    cols = [dict(v, seat=str(i)) for i, v in enumerate(views)]
    base = dict(op="open", work=1, audience="joint", authorized=True, views=cols)
    more = dict(op="more", work=1, version=1)
    app = dict(base, op="append", version=1)
    marked = [dict(v, messages=v["messages"] + [["选择", []]]) if i == 1 else v
              for i, v in enumerate(cols)]
    grouped = dict(base, views=marked, choiceGroups=[[1, 1, 0]])
    split = [[1, 0, 0], [0, 1, 0]]
    logged = dict(app, mode="auto", views=[dict(v, messages=v["messages"] +
                  [["暗置", ["甲", "乙", "丙"]]]) for v in cols])
    conflict = dict(base, views=[dict(cols[0], initial=dict(cols[0]["initial"],
                    days=cols[0]["initial"]["days"] + 1)), *cols[1:]])
    def send(rows):
        data = "".join(json.dumps(x, ensure_ascii=False) + "\n" for x in rows).encode()
        replies = [json.loads(x) for x in run(exe, data=data).splitlines()]
        require(len(replies) == len(rows), "响应行数")
        return replies
    rows = [base, logged, app, more, dict(more, work=0), dict(base, authorized=False),
            dict(base, views=cols[::-1]), dict(base, choiceGroups=[[0, 0, 0]]),
            dict(base, mode="temporary"), more, more, conflict, dict(more, version=2),
            grouped, dict(grouped, op="append", version=3, choiceGroups=split),
            dict(grouped, op="append", version=3, choiceGroups=split[::-1]),
            dict(base, views=marked), dict(grouped, choiceGroups=split), more]
    ans = send(rows)
    statuses = "partial recorded invalid partial invalid invalid invalid invalid partial partial partial contradiction contradiction partial invalid invalid invalid partial invalid"
    require([r["status"] for r in ans] == statuses.split(), [r["status"] for r in ans])
    require([r["version"] for r in ans] == [1]*8+[None,1,1,2,2,3,3,3,3,4,4], "版本污染")
    require(ans[8]["temporary"] and not ans[9]["results"] and not ans[9]["complete"], "空批或临查")
    keep = [0, 3, 9, 10, 11, 12, 13, 17]
    require(send([rows[i] for i in keep]) == [ans[i] for i in keep], "对照响应不一致")
    for i in range(3):
        solo = dict(op="open", work=1, audience=str(i), views=[cols[i]])
        a, b, c = send([solo, dict(app, version=1), more])
        require([a["status"], b["status"], c["status"]] == ["partial", "invalid", "partial"]
                and [a,c] == send([solo,more]), "单席隔离")
    print("协议 19/8 行，单席各 3/2 行通过")


def generated():
    def src(name):
        return (build / "ir/Protagonist" / (name + ".c")).read_text("utf8")
    def body(file, symbol):
        return re.search(r"^LEAN_EXPORT [^\n;]+ l_Joint_" + symbol +
                         r"\([^;\n]*\)\s*\{([\s\S]*?)(?=^LEAN_EXPORT|\Z)", src(file), re.M)[1]
    for file, symbols in [("Main", ["serve"]), ("Protocol", ["request", "handle", "installGrant", "Session_run"]),
                          ("Schedule", ["Session_advance", "Session_one", "StepReuse_Traversal_full",
                                        "StepReuse_Traversal_hint"])]:
        for symbol in symbols:
            require("= l_Joint_" + symbol + "(" in src(file), symbol)
    for file, caller, callee in [
        ("Schedule", "Session_one", "Session_workItem"),
        ("Schedule", "Session_visit", "Init_fetch"),
        ("StepTraversal", "StepReuse_Traversal_ask", "StepReuse_request"),
        ("StepReuse", "StepReuse_request", "StepReuse_original"),
    ]:
        require(body(file, caller).count("= l_Joint_" + callee + "(") == 1, caller)
    for name in ["first", "allRows"]:
        f = body("StepTraversal", "StepReuse_Traversal_" + name)
        require(re.findall(r"lean_apply_\d+\(x_\d+", f) == ["lean_apply_3(x_5"], name)
    for name in ["one", "workItem", "visit", "dispatch", "rooted", "priorItem"]:
        require(not re.search(r"= l_Joint_(search|forest|Session_batch|Session_page)\(",
                              body("Schedule", "Session_" + name)), name)
    print("生成 C 静态调用点、回调与直接绕行检查通过")


def native():
    lines = exe.with_suffix(".exe.rsp").read_bytes().splitlines()
    require(b"Main.c.o" in lines[0], "链接布局变化")
    with tempfile.TemporaryDirectory(dir=".lake", prefix="bucket-chain-") as folder:
        work = Path(folder)
        rsp = work / "audit.rsp"
        rsp.write_bytes(b"\n".join(lines[1:]) + b"\n")
        c, binary = work / "session.c", work / "session.exe"
        run(*lean, "-c", c, tests / "SessionCheck.lean")
        run("leanc", "-O2", "-o", binary, c, "@" + str(rsp))
        print(run(binary).strip())


def certificates():
    groups = {
        "Joint": "fair writing_surj start_iff begin_total transfer forest_sound forest_complete forest_fast_complete forest_total forest_labels batch_ok universal_iff restore_path per_history additions_iff additions_unique report_iff failed_keeps",
        "Joint.Session": "layer_eq visit_eq priorItem_eq workItem_eq one_eq one_strip advance_strip run_strip run_forget start_covered append_covered record_covered pending_iff advance_ok advance_add run_steps run_covered page_eventually eventual_hit history_union_iff key_union_iff",
        "Joint.Init": "compute_eq fetch_eq retained",
        "Joint.StepReuse": "instHashableKey trace afterScope committedScope resumedScope onceScope once",
        "Joint.StepReuse.Traversal": "boundedScope hint_eq full_eq Calls.extendScope",
        "Std.DHashMap": "get?_empty get?_insert mem_toList_iff_get?_eq_some",
    }
    pieces = ["import Protagonist.Projection\nimport Protagonist.Protocol"]
    for name in ["InitProtocol", "GrantCheck", "BucketCheck", "Reindex", "IntakeCheck", "SessionCheck", "Bridge"]:
        path = (here if name == "Bridge" else tests) / (name + ".lean")
        src = path.read_text("utf8")
        if name != "Bridge":
            # 逐文件原样检查，SessionCheck 另以原生运行。
            log = run(*lean, path)
            print(name, "完整通过", digest(path), next((x for x in log.splitlines() if "通过" in x), ""))
        pieces.append(re.sub(r"(?m)^import .*", "", src))
        ns = re.search(r"(?m)^namespace (\S+)", src)[1]
        names = re.findall(r"(?m)^theorem (\S+)", src)
        groups[ns] = groups.get(ns, "") + " " + " ".join(names)
    roots = [ns+"."+name for ns, names in groups.items() for name in names.split()]
    pieces.append('#eval IO.println "BEGIN_ROOTS"')
    for r in roots:
        pieces.append(f"#check {r}\n#print axioms {r}")
    out = run(*lean, "--stdin", data="\n".join(pieces).encode())
    records = out.split("BEGIN_ROOTS\n")[-1]
    ax = re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", records)
    require([name for name, _ in ax] == roots, ("公理记录顺序或名称异常", set(roots) ^ {a for a, _ in ax}))
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    for name, values in ax:
        require(not values or set(re.split(r",\s*", values)) <= allowed, name + values)
    print(len(roots), "根，全称类型及传递公理")
    print(records.rstrip())


if __name__ == "__main__":
    print(run("lean", "--version").strip())
    sources()
    generated()
    protocol()
    native()
    for case in ["StepCheck", "TraversalCheck"]:
        print(run(*lean, tests / (case + ".lean")).strip().splitlines()[-1])
    certificates()

