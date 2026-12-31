"""保留真实 Main，在临时目录仅对具名生产函数计次，逐批与未插桩字节比较。"""
from pathlib import Path
import argparse
import json
import re
import os
import subprocess as sp
from tempfile import TemporaryDirectory
from ReviewFault import HERE, ROOT, BUILD, EXE, RSP, require, sha


SOURCE = {
    "Calculus/Machine": ["Rule_Machine_normalize", "Rule_Machine_execute"],
    "Protagonist/Initialization": ["Joint_Init_readWriting", "Joint_Init_computeParsed"],
    "Protagonist/CastStage": ["Joint_CastStage_keep"],
    "Protagonist/Propagation": ["Joint_Support_RowScan_commit", "Joint_Support_dependents"],
    "Protagonist/Factor": ["Joint_Support_Network_run"],
    "Protagonist/Frontier": ["Joint_Frontier_remaining"],
    "Protagonist/ActionCards": ["Joint_Action_cardTest"],
    "Protagonist/EffectSupport": ["Joint_EffectSupport_keep"],
    "Protagonist/Interval": ["Joint_Interval_keep", "Joint_Interval_link",
        "Joint_Interval_demand", "Joint_Interval_anyChoice", "Joint_Interval_agrees"],
    "Protagonist/Protocol": ["Joint_request"],
}
INPUT = HERE.parent / "example.jsonl"


def lock():
    files = [EXE, RSP, INPUT, Path(__file__), HERE/"ReviewFault.py"]
    files += [ROOT / v.strip('"') for v in RSP.read_text("utf8").splitlines() if ".c.o" in v]
    files += [BUILD / "ir" / (src + ".c") for src in SOURCE]
    return {f.relative_to(ROOT).as_posix(): sha(f) for f in files}


def watch(code, name, fields):
    header, = re.findall(r"LEAN_EXPORT \S+ l_" + name + r"\([^\n]+\) \{", code)
    typedef = header.split()[1]
    params = ",".join(re.findall(r"x_\d+", header))
    label = name.removeprefix("Joint_")
    method = "probe_" + name
    # 原路径透传所有实参，包括所有权，不检查或保存隐藏状态。
    body = f"\n{typedef} v = {method}({params});\n"
    if name == "Joint_request":
        body += ('void *logfile=fopen(getenv("JOINT_METER_FILE"),"ab"); if(!logfile) __builtin_trap();'
                 'for(unsigned i=0;i<'+str(len(fields))+';i++) {'
                 'fprintf(logfile,"%llu ",counts[i]); counts[i]=0;} fprintf(logfile,"%c",10); fclose(logfile);\n')
    else:
        body += f"counts[{len(fields)}]++;\n"
        fields.append(label)
        if typedef == "uint8_t":
            body += f"counts[{len(fields)}]+=!v;\n"
            fields.append(label + "_false")
    return code.replace(header, header.replace("l_"+name, method)) + (
        "\n" + header + body + "return v;\n}\n")


def build(td, fields):
    lines = RSP.read_text("utf8").splitlines()
    require("Main.c.o" in lines[0], "Main")
    for src, names in SOURCE.items():
        code = (BUILD/"ir"/(src + ".c")).read_text("utf8")
        decl = "extern unsigned long long counts[];\n"
        if src.endswith("/Protocol"):
            decl = ('extern int fprintf(void*, const char*, ...); extern int fclose(void*);\n'
                    'extern void* fopen(const char*,const char*); extern char* getenv(const char*);\n'
                    f'unsigned long long counts[{len(fields)}];\n')
        for name in names:
            code = watch(code, name, fields)
        c = td/(src.split("/")[-1] + ".c")
        c.write_text(decl + code, encoding="utf8")
        obj = c.with_suffix(".o")
        sp.run(["leanc", "-O2", "-c", c, "-o", obj], cwd=ROOT, check=True)
        i, = [i for i,l in enumerate(lines) if "/"+src+".c.o" in l.replace("\\\\","/").replace("\\","/")]
        lines[i] = '"'+obj.as_posix()+'"'
    rsp = td/"watch.rsp"
    rsp.write_text("\n".join(lines)+"\n", encoding="utf8")
    out = td/"watch.exe"
    sp.run(["leanc", "-O2", "-o", out, "@"+str(rsp)], cwd=ROOT, check=True)
    return out


def run(exe, **options):
    return sp.run([exe], cwd=ROOT, input=INPUT.read_bytes(), capture_output=True,
                  check=True, timeout=1200, **options)


def measure():
    before = lock()
    fields = []
    with TemporaryDirectory(prefix="joint-observe-") as temp:
        directory = Path(temp).resolve()
        exe = build(directory, fields)
        tracefile = directory/"meter.txt"
        probe = run(exe, env=dict(os.environ, JOINT_METER_FILE=str(tracefile)))
        plain = run(EXE)
        require(not plain.stderr and not probe.stderr and probe.stdout == plain.stdout, "程序答复差异")
        rows = []
        for line, reply, trace in zip(INPUT.read_bytes().splitlines(),
                plain.stdout.splitlines(), tracefile.read_bytes().splitlines(), strict=True):
            result = json.loads(reply)
            require(result["status"] == "partial" and not result["complete"], result)
            counts = dict(zip(fields, map(int, trace.split()), strict=True))
            rows.append(dict(op=json.loads(line)["op"], keys=len(result["results"]), counts=counts))
            print(rows[-1], flush=True)
    require(not directory.exists() and lock() == before, "清理或对象版本")
    return {"程序": sha(EXE), "锁定": before, "答复逐字相同": True, "逐次": rows}


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--save", action="store_true")
    args = parser.parse_args()
    evidence = measure()
    if args.save:
        Path(__file__).with_suffix(".json").write_text(
            json.dumps(evidence, indent=2, ensure_ascii=False)+"\n", encoding="utf8", newline="\n")
