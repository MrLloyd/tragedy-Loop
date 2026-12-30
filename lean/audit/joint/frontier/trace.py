"""在临时目录重链接验收入口。正式正向和求解器源文件、对象均只读。"""
from collections import Counter
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess as sp
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
BUILD = ROOT / ".lake/build"
EXE = BUILD / "bin/protagonist.exe"
FIXTURE = HERE.parent / "reuse/suffix-paths/paths.json"
IR = BUILD / "ir"
TRACE = HERE / "Trace.lean"


def check(cond, where):
    if not cond:
        raise RuntimeError(where)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def wire(value):
    return (json.dumps(value, ensure_ascii=False, separators=(",", ":")) + "\n").encode()


def enter(source, symbol, call, slots):
    """只改函数入口，所有实参加一个引用后传给 Lean 的 IO 导出函数。"""
    args = [f"x_{i}" for i in slots]
    sig = r"(LEAN_EXPORT lean_object\* " + symbol + r"\([^)]+\) \{)"
    decl = ", ".join(["lean_object*"] * (len(args) + 1))
    body = "".join(f"lean_inc({x}); " for x in args)
    params = ", ".join(args + ["lean_box(0)"])
    code = (f"extern lean_object* {call}({decl});\n" + r"\1" +
            f"\n{body}lean_dec({call}({params}));\n")
    patched, n = re.subn(sig, code, source)
    check(n == 1, (symbol, n))
    return patched


def change(source, module):
    if module == "Protagonist/Schedule":
        source = enter(source, "l_Joint_Session_pick", "trace_pick", [1])
        return enter(source, "l_Joint_Session_visit", "trace_visit", [2])
    if module == "Protagonist/Initialization":
        return enter(source, "l_Joint_Init_compute", "trace_word", [2])
    if module == "Rules/Flow":
        return enter(source, "l_Rule_Flow_beginGame", "trace_root", [3])
    if module == "Protagonist/StepReuse":
        return enter(source, "l_Joint_StepReuse_original", "trace_key", [1])
    if module == "Calculus/Machine":
        source = enter(source, "l_Rule_Machine_normalize", "trace_norm", [2])
        source = enter(source, "l_Rule_Machine_execute", "trace_exec", [2, 3, 4])
        # 单次负测调用历史首边，丢弃计算值。额外实参由 Lean 传入，保持原调用的借用约定。
        return source + """
lean_object* repeat_old_edge(lean_object* p, lean_object* s, lean_object* n, lean_object* l, lean_object* world) {
    lean_dec(l_Rule_Machine_execute(p, s, n, l));
    return lean_io_result_mk_ok(lean_box(0));
}
"""
    if module == "Protagonist/FrontierCut":
        name = "l_Joint_FrontierCut_choose"
        target = "LEAN_EXPORT lean_object* " + name + "(lean_object* x_1, lean_object* x_2) {"
        check(source.count(target) == 1, "切点调用点")
        source = source.replace(target, target.replace(name, "real_cut"))
        return source + """
extern char* getenv(const char*);
extern lean_object* trace_cut(lean_object*, lean_object*, lean_object*, lean_object*);
""" + target + """
    lean_inc(x_1); lean_inc(x_2);
    lean_object* r = real_cut(x_1,x_2);
    if (getenv("TRACE_UNKNOWN")) {
        lean_dec(r);
        r = lean_box(0);
    }
    lean_inc(r);
    lean_dec(trace_cut(x_1,x_2,r,lean_box(0)));
    return r;
}
"""
    raise ValueError(module)


def build(tmp):
    rsp = EXE.with_suffix(".exe.rsp").read_text(encoding="utf8").splitlines()
    check("Main.c.o" in rsp.pop(0), "验收替换入口")
    compiler = ["leanc", "-O2"]
    modified = {}
    for module in ["Protagonist/Initialization", "Rules/Flow", "Calculus/Machine",
                   "Protagonist/StepReuse", "Protagonist/FrontierCut", "Protagonist/Schedule"]:
        src = IR / (module + ".c")
        modified[module] = sha(src.read_bytes())
        path = tmp / src.name
        path.write_text(change(src.read_text(encoding="utf8"), module), encoding="utf8")
        index, = [i for i, x in enumerate(rsp)
                  if f"/{module}.c.o" in x.replace("\\\\", "/").replace("\\", "/")]
        obj = path.with_suffix(".o")
        sp.run([*compiler, "-c", path, "-o", obj], cwd=ROOT, check=True)
        rsp[index] = '"' + obj.as_posix() + '"'
    src = tmp / "Trace.c"
    sp.run(["lean", "-R", HERE, "-c", src, TRACE], check=True, cwd=ROOT,
           env=dict(os.environ, LEAN_PATH=str(BUILD/"lib/lean")))
    link = tmp / "test.rsp"
    link.write_text("\n".join(rsp)+"\n", encoding="utf8")
    out = tmp / "test.exe"
    sp.run([*compiler, "-o", out, src, "@"+str(link)], cwd=ROOT, check=True)
    return out, modified


def examples():
    """读各席已授权记录。取正常复原至①、②入口两段，其中无新增选择组。"""
    rows = json.loads(FIXTURE.read_bytes())["paths"]
    for m in rows:
        for case in m["cases"]:
            start = dict(case["start"], work=2)
            queries = [start]
            for v, phase in enumerate(("1", "2"), 1):
                views = []
                for a,b in zip(start["views"], case["update"]["views"], strict=True):
                    msgs = b["messages"]
                    n = len(a["messages"])
                    check(msgs[:n] == a["messages"], "消息前缀")
                    i = msgs.index(["盘面", ["阶段", "=", phase, ";"]], n)
                    check(all(x[0] == "盘面" for x in msgs[n:i+1]), "公开整步")
                    views.append(dict(a, messages=msgs[:i+1]))
                queries.append(dict(start, op="append", work=1, version=v, views=views))
            queries += [dict(op="more", work=2, version=3),
                        dict(queries[-1], version=3), dict(op="more", work=2, version=4)]
            yield m["module"]+"/"+start["audience"], b"".join(map(wire,queries))


def run(binary, data, fault=""):
    env = os.environ.copy()
    env.pop("TRACE_UNKNOWN", None)
    if fault == "unknown":
        env["TRACE_UNKNOWN"] = "1"
    result = sp.run([binary]+([fault] if fault else []), input=data, cwd=ROOT,
                    stdout=-1, stderr=-1, timeout=180, env=env)
    check(result.returncode == 0 and not result.stderr,
          (fault, result.returncode, result.stderr[-500:], result.stdout[-400:]))
    return result.stdout.splitlines(keepends=True)


def violations(row):
    out = [k for k in ("reset","lostBranch","cutErrors") if row[k]]
    if not row["linked"]:
        out.append("ticketMismatch")
    out += [k for k,v in row["counts"].items() if k.startswith("duplicate") and v]
    return out


def collect(probe, case, data, progress):
    gold = run(EXE,data)
    lines = run(probe,data)
    check(len(lines)==2*len(gold)==2*len(data.splitlines()), case)
    check(lines[::2] == gold, (case,"与未插桩回复不同"))
    rows = []
    for i,(query,response,log) in enumerate(zip(data.splitlines(),gold,lines[1::2],strict=True)):
        q, r, row = map(json.loads,(query,response,log))
        check(r["status"]=="partial" and not r["complete"],(case,i,r["status"]))
        bad = violations(row)
        check(not bad,(case,i,bad,row))
        row.update(op=q["op"],version=r["version"],work=q["work"],reply=sha(response))
        if q["op"] != "open":
            progress.update(row["counts"])
            progress.update({k:row[k] for k in ["rootReads","cellReads","cutTests","matched","reset"]})
        rows.append(row)
    return dict(case=case,input=sha(data),rows=rows)


def mutations(probe, data):
    req = b"".join(data.splitlines(keepends=True)[:2])
    gold = run(EXE,req)
    errors = {}
    for f,key in [("repeat","duplicateEdge"),("reset","reset"),
                  ("drop","lostBranch"),("unknown","cutErrors")]:
        output = run(probe,req,f)
        check(len(output)==4, f)
        row = json.loads(output[-1])
        same = output[::2]==gold
        bad = violations(row)
        check(key in bad and same, (f,bad,same))
        errors[f]=dict(sameReplies=same,detected=bad,observed=row)
    return errors


def lock():
    files = [EXE,EXE.with_suffix(".exe.rsp")]
    for line in files[1].read_text(encoding="utf8").splitlines():
        if ".c.o" in line:
            files.append(ROOT / line.strip('"'))
    return {f.relative_to(ROOT).as_posix():sha(f.read_bytes()) for f in files}


def main():
    global ROOT, BUILD, EXE, IR
    parser = argparse.ArgumentParser()
    parser.add_argument("--root", type=Path, default=ROOT, help="已独立构建的 lean 目录")
    parser.add_argument("--out", type=Path, help="保存完整脱敏记录，默认只打印摘要")
    args = parser.parse_args()
    ROOT = args.root.resolve()
    BUILD = ROOT/".lake/build"
    EXE = BUILD/"bin/protagonist.exe"
    IR = BUILD/"ir"
    records = lock()
    version = sp.check_output(["lean","--version"]).decode().strip()
    check("version 4.19.0," in version, version)
    jobs = dict(examples())
    check(len(jobs)==36, "样本数")
    totals = Counter()
    with TemporaryDirectory(dir=HERE) as tmp:
        probe, generated = build(Path(tmp))
        faults = mutations(probe, jobs["FS/joint"])
        rows = []
        for case,data in jobs.items():
            item = collect(probe, case, data, totals)
            rows.append(item)
            print(case, sum(x["matched"] for x in item["rows"]), flush=True)
    check(records == lock(), "构建期间对象发生变化，不沿用本轮记录")
    check(all(totals[k]>0 for k in ["normal","edges","matched","rootReads","firstAtOldPrefix"]),
          "关键路径未执行")
    sp.run([sys.executable,"-B",HERE.parent/"test_launcher_time.py"],check=True)
    summary = dict(version=version,exe=records[EXE.relative_to(ROOT).as_posix()],
                   objectManifest=sha(wire(records)),instrumentedSources=generated,
                   files={p.name:sha(p.read_bytes()) for p in [TRACE,Path(__file__),FIXTURE]},
                   totalsAfterOpen=totals,mutations=faults,cases=rows)
    if args.out:
        with args.out.open("xb") as out:
            out.write(wire(summary))
    print(len(rows), totals)


if __name__ == "__main__":
    try:
        main()
    except sp.TimeoutExpired as exc:
        raise SystemExit("外部测量截止，本轮中止，未验收") from exc
