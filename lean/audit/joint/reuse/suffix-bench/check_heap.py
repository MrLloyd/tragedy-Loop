"""c1 同顺序快照。验证选尾、日志和表引用，按首次触及去重。"""
from collections import Counter
from pathlib import Path
import json
import subprocess as sp
import sys
import tempfile

from compare_builds import CANDIDATE, HERE, provenance, three

sys.path.insert(0, str(HERE.parent / "bucket-heap"))
from check_rows import EXTRA, source
from measure_heap import check, controls, reference, sha, here, root

SAME = r"""
lean_object *same_object(lean_object *x, lean_object *y, lean_object *world) {
    return lean_io_result_mk_ok(lean_box(x == y));
}
"""

DECLS = """
@[extern "cost_rows"] opaque inspectRows (x y : @& Row) : IO UInt64
@[extern "same_object"] opaque sameObject {α : Type} (x y : @& α) : IO Bool

def account :"""

AUDIT = """
    let some e := after.log.getLast? | throw (IO.userError "日志为空")
    unless ← sameObject e.after after.now do throw (IO.userError "末项未共用当前行")
    unless before.log.length + 1 == after.log.length do throw (IO.userError "日志长度")
    for old in before.log, next in after.log do
      unless ← sameObject old next do throw (IO.userError "前缀事件未共用")
    let z ← inspectRows before.now after.now
    IO.eprintln s!"rows {before.now.length} {z} {before.log.length}"
    let row ← visit after.now"""

TICKET = """
    let some entry := t.delta.get? k | throw (IO.userError "找不到格")
    unless ← sameObject entry.value r.answer.value do throw (IO.userError "票未共用答案")
    account k r.answer.value"""


def probe():
    provenance()
    check(sha((here/"check_rows.py").read_bytes()) ==
          "bc2b21ae88bef9cbc460493c2732db4f7cd122e5169e025240cd22a1a6d07946", "行计数器")
    check(sha((here/"measure_heap.py").read_bytes()) ==
          "08fe9109e9b63630b78b60307f5810407a556bdbc6207dd8fd37f4e6b9a97702", "计量脚本")
    lean = source(here/"Profile.lean","f7c09fd83eefcc795c3d8aff75302bc9b581f43d7a85da1ca456a9ab643568be")
    heap = source(here.parent/"edge-cost/Heap.c","8271fa3be3bd544ecb016285723c8cdba01518fd36bbbdfd434ab7c99797d706")
    for old, new in [("def account :", DECLS), ("    let row ← visit after.now", AUDIT),
                     ("    account k r.answer.value", TICKET)]:
        check(lean.count(old) == 1, old)
        lean = lean.replace(old, new)
    exe = root/".lake/build/bin/protagonist.exe"
    check(sha(exe.read_bytes()) == CANDIDATE, "程序摘要")
    rsp = exe.with_suffix(".exe.rsp").read_text().splitlines()
    check("Main.c.o" in rsp[0] and sum("Main.c.o" in line for line in rsp)==1, "主入口")
    with tempfile.TemporaryDirectory(dir=root/".lake") as folder:
        tmp = Path(folder)
        (tmp/"Profile.lean").write_text(lean, encoding="utf8")
        (tmp/"Heap.c").write_text(heap + EXTRA + SAME, encoding="utf8")
        (tmp/"probe.rsp").write_text("\n".join(rsp[1:])+"\n")
        sp.run(["lake","-f","protagonist.toml","env","lean","-R",tmp,"-c",tmp/"Profile.c",
                tmp/"Profile.lean"],cwd=root,check=True)
        sp.run(["leanc","-O2","-o",tmp/"probe.exe",tmp/"Profile.c",tmp/"Heap.c",
                "@"+str(tmp/"probe.rsp")],cwd=root,check=True)
        p = sp.run([tmp/"probe.exe"],input=b"".join(controls()[1]),capture_output=True,
                   timeout=180)
        if p.returncode:
            raise RuntimeError((p.returncode, p.stderr.decode()[-400:]))
        check(p.stdout=="".join(reference()[1]["lines"]).encode(), "回复")
        return p.stderr.decode().splitlines()


def verify(lines):
    head, *records, end = lines
    check(head.startswith("page ") and end.startswith("rest "), "头尾")
    bare, base, delta, tickets = map(int,head.split()[1:])
    check((base,delta,tickets) == (0,7217,7217), "表大小")
    keys, paths, rest = map(int,end.split()[1:])
    names = "fields tail values pairs row pc events log shell".split()
    totals, lengths, distribution = Counter(), Counter(), Counter()
    i = norm = execs = 0
    while i < len(records):
        row = records[i].split()
        i += 1
        if row[0] == "norm":
            norm += 1
            totals["norm"] += int(row[1])
            continue
        check(row[0]=="rows", "缺行")
        b, word, prefix = map(int,row[1:])
        shared, seen = divmod(word, 1<<32)
        fields = records[i].split()
        i += 1
        check(fields[0]=="exec", "执行结果")
        data = dict(zip(names,map(int, fields[1:]),strict=True))
        a, k = data["fields"],data["tail"]
        check(0 <= seen <= a and data["row"] == 24*(a-seen), "首次触及")
        check(0 <= shared <= k <= min(a,b), "尾长越界")
        lengths[b,a] += 1
        distribution[k,shared] += 1
        totals.update(data)
        totals.update(shared=shared, seen=seen, prefix=prefix, exact=int(a==b and shared==k))
        execs += 1
    check(norm == 729 and execs == 6488, "票数")
    check(lengths == {(128,128):6488} and totals["tail"]==764486, "固定输入行分布")
    extra = sum(totals[k] for k in names[2:])+totals["norm"]+keys+paths+rest
    old = json.loads((here.parent/"bucket-cost/evidence.json").read_bytes())["audit"][1]["heap"]
    check(old["bare"] == 26272 and sum(old.values())-old["bare"] == 46440218, "对照")
    print("构建", CANDIDATE)
    print("共用答案",tickets,"当前行与末项同址",execs,"旧事件同址",totals["prefix"])
    print("前后行长度及对数",sorted(lengths.items()))
    print("结构尾长、同址尾长及对数",sorted(distribution.items()))
    print("行与票",dict(totals))
    print("去表",bare,"键",keys,"地址",paths,"其余",rest,"新增",extra)
    print("对照总量",sum(old.values()),"候选总量",bare+extra,"差",bare+extra-sum(old.values()))
    check(totals["exact"] == execs, "物理共享未覆盖全部合格尾")


if __name__ == "__main__":
    verify(probe())
