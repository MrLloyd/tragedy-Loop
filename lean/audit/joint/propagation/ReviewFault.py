"""对真实链接对象做隔离的短路、漏回唤和错误继承负测，在临时目录完成并清理。"""
from pathlib import Path
import argparse
import hashlib
import json
import os
import re
import subprocess as sp
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
BUILD = ROOT / ".lake/build"
EXE = BUILD / "bin/protagonist.exe"
RSP = EXE.with_suffix(".exe.rsp")
MOD = BUILD / "ir/Protagonist"
FLAGS = {"disable":"domains", "unknown":"domains", "extra":"dual", "old":"renew",
         "omission":"wake", "silent":"silent", "replay":"progress"}


def require(ok, note):
    if not ok:
        raise RuntimeError(str(note))


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def wrap(code, symbol, body):
    name = "l_Joint_" + symbol
    header, = re.findall(r"LEAN_EXPORT [^ (\n]+ " + name + r"\([^\n]+\) \{", code)
    return code.replace(header, header.replace(name, "review_" + symbol)) + (
        "\nextern char* getenv(const char*);\n" + header + "\n" + body + "\n}\n")


def change(code, item):
    if item == "CastStage":
        return wrap(code, "CastStage_keep", """
if (getenv("REVIEW_disable")) {
    lean_dec(x_1); lean_dec(x_3); lean_dec(x_4); lean_dec(x_5);
    return 1;
}
uint8_t ok = review_CastStage_keep(x_1,x_2,x_3,x_4,x_5,x_6);
return getenv("REVIEW_extra") ? 0 : ok;""")
    if item == "PlotSupport":
        return wrap(code, "Plot_Context_keep", """
uint8_t ok = review_Plot_Context_keep(x_1,x_2,x_3,x_4,x_5,x_6,x_7);
return getenv("REVIEW_unknown") ? 1 : ok;""")
    if item == "Propagation":
        return wrap(code, "Support_dependents", """
lean_object* out = review_Support_dependents(x_1,x_2);
if (getenv("REVIEW_omission")) { lean_dec(out); return lean_box(0); }
return out;""")
    if item == "Frontier":
        return wrap(code, "Frontier_remaining", """
lean_object* out = review_Frontier_remaining(x_1,x_2,x_3,x_4,x_5);
if (getenv("REVIEW_silent") && !lean_is_scalar(out)) {
    lean_object* tail = lean_ctor_get(out,1);
    lean_inc(tail); lean_dec(out);
    return tail;
}
return out;""")
    if item == "Schedule":
        return wrap(code, "Session_start", """
extern unsigned int review_starts;
++review_starts;
return review_Session_start(x_1,x_2,x_3);""")
    if item == "Interval":
        # Normal 是借用参数，按实际 boxed 桥核对释放位置。
        require("x_5 = l_Joint_Interval_keep(x_1, x_2, x_3, x_4);\nlean_dec(x_3);" in code,
                "Interval.keep 所有权变化")
        boxed = "LEAN_EXPORT lean_object* l_Joint_Interval_keep(" in code
        require(boxed or "LEAN_EXPORT uint8_t l_Joint_Interval_keep(" in code,
                "Interval.keep 返回值变化")
        return wrap(code, "Interval_keep", """
if (getenv("REVIEW_replay")) {
    lean_dec(x_1); lean_dec(x_2); lean_dec(x_4);
    return BYPASS;
}
return review_Interval_keep(x_1,x_2,x_3,x_4);""".replace("BYPASS","lean_box(1)" if boxed else "1"))
    if item == "EffectSupport":
        return wrap(code + "\nunsigned int review_starts = 0;\n", "EffectSupport_keep", """
static lean_object* first = 0;
if (getenv("REVIEW_replay")) {
    lean_dec(x_1); lean_dec(x_2); lean_dec(x_3); lean_dec(x_4);
    return 1;
}
if (getenv("REVIEW_old")) {
    if (!first && review_starts == 1) { first = x_1; lean_inc(first); }
    if (first && review_starts == 2) {
        lean_inc(first); lean_inc(x_2); lean_inc(x_3); lean_inc(x_4);
        uint8_t old = review_EffectSupport_keep(first,x_2,x_3,x_4);
        uint8_t fresh = review_EffectSupport_keep(x_1,x_2,x_3,x_4);
        return old && fresh;
    }
}
return review_EffectSupport_keep(x_1,x_2,x_3,x_4);""")
    raise ValueError(item)


MODULES = ["CastStage", "PlotSupport", "Propagation", "Frontier", "Schedule", "EffectSupport"]
if "Interval.c.o" in RSP.read_text(encoding="utf8"):
    MODULES.append("Interval")


def objects():
    lines = RSP.read_text(encoding="utf8").splitlines()
    require("Main.c.o" in lines.pop(0), "实际链接入口已变更")
    return lines


def lock():
    files = [EXE, RSP, ROOT / "tests/configs.json", HERE.parent / "example.jsonl",
             Path(__file__), HERE / "ReviewFault.lean", HERE / "ReviewPath.lean"]
    files += [ROOT / line.strip('"') for line in objects() if ".c.o" in line]
    files += [MOD / (item + ".c") for item in MODULES]
    return {str(f.relative_to(ROOT).as_posix()):sha(f) for f in files}


def link(target, name, corrupt):
    lines = objects()
    if corrupt:
        for m in MODULES:
            code = (MOD / (m + ".c")).read_text(encoding="utf8")
            src = target / (m + ".c")
            src.write_text(change(code, m), encoding="utf8")
            obj = target / (m + ".o")
            sp.run(["leanc", "-O2", "-c", src, "-o", obj], cwd=ROOT, check=True)
            i, = [i for i, row in enumerate(lines)
                  if f"/Protagonist/{m}.c.o" in row.replace("\\\\","/").replace("\\","/")]
            lines[i] = '"' + obj.as_posix() + '"'
    c = target / (name + ".c")
    rsp = target / "link.rsp"
    rsp.write_text("\n".join(lines)+"\n", encoding="utf8")
    sp.run(["lean", "-R", HERE, "-c", c, HERE / (name + ".lean")], cwd=ROOT, check=True,
           env=dict(os.environ,LEAN_PATH=str(BUILD / "lib/lean")))
    out = target / (name + ("Temp" if corrupt else "") + ".exe")
    sp.run(["leanc", "-O2", "-o", out, c, "@" + str(rsp)], cwd=ROOT, check=True)
    return out


def run(binary, args, fault=None):
    env = {k:v for k,v in os.environ.items() if not k.startswith("REVIEW_")}
    if fault:
        env["REVIEW_" + fault] = "1"
    p = sp.run([binary] + args, cwd=ROOT, stdout=sp.PIPE, env=env, check=True, timeout=240)
    return [json.loads(row) for row in p.stdout.splitlines()]


def audit(binary, flags, fault=None):
    result = {}
    for row in run(binary, flags, fault):
        result.update(row)
    return result


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--out", type=Path, help="额外保存脱敏记录，不覆盖旧文件")
    opts = parser.parse_args()
    before = lock()
    with TemporaryDirectory(dir=HERE) as td:
        td = Path(td)
        names = list(dict.fromkeys(FLAGS.values()))
        gold = audit(link(td, "ReviewFault", False), names)
        print(gold, flush=True)
        binary = link(td, "ReviewFault", True)
        require(gold == audit(binary, names), "未激活的负测探针改变输出")
        bad = {}
        for key, tag in FLAGS.items():
            entry = audit(binary, [tag], key)[tag]
            print(key,entry,flush=True)
            require(entry != gold[tag], ("未能分辨", key))
            bad[key] = entry
        require(gold["domains"]["legal"] == 24 and 0 < gold["domains"]["denied"] < 24 and
                bad["disable"]["denied"] == bad["unknown"]["denied"] == 0, "制作级反向传播")
        require(gold["dual"]["hint"] and gold["dual"]["structure"] and
                not bad["extra"]["hint"] and not bad["extra"]["structure"] and
                bad["extra"]["before"] == 0 and bad["extra"]["restored"] and
                gold["dual"]["keys"] == bad["extra"]["keys"] == 1, "原串掩盖错删")
        require(gold["renew"]["old"] == 0 and gold["renew"]["same"] and
                bad["old"]["append"] == 0 and bad["old"]["reopen"] == 1, "旧目标排除污染")
        require(gold["wake"]["remaining"] == 3 and bad["omission"]["remaining"] > 3 and
                bad["omission"]["joint"] == gold["wake"]["joint"], "漏回唤")
        require(gold["silent"]["actual"] == 2 and bad["silent"]["actual"] < 2, "静默兄弟")
        require(gold["progress"]["expected"] == gold["progress"]["actual"] >
                bad["replay"]["actual"], "跳过效果传播")
        paths = run(link(td, "ReviewPath", False), [])
    require(len(paths) == 9 and len({r["module"] for r in paths}) == 9 and
            all("ok" in row for row in paths), "九配置独立路径")
    after = lock()
    require(before == after, ("对象漂移，需要重新测量",
            [p for p in before.keys() | after.keys() if before.get(p) != after.get(p)]))
    manifest = hashlib.sha256(json.dumps(before, sort_keys=True).encode()).hexdigest()
    out = dict(version=sp.check_output(["lean", "--version"]).decode().strip(),
               executable=sha(EXE), manifest=manifest, original=gold, faults=bad, paths=paths)
    if opts.out:
        with opts.out.open("x", encoding="utf8") as f:
            json.dump(out, f, indent=2, ensure_ascii=False)
            f.write("\n")
    print("九配置四权限逐边复查及七类污染检测通过")


if __name__ == "__main__":
    main()
