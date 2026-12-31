"""按原 frontier 验收样本及全部阈值另测新增的原位队列和两类未中。

只在临时目录生成探针。正式求解器和原始验收文件始终只读。
原脚本负责字节比对、调用检查、四个负测及对象锁定。本脚本额外按原版快照
独立计算每次 pick 的位置、两段余量和复核序号，检查先前已扣地址逐个重取。
"""
import importlib.util
import json
from pathlib import Path
import subprocess as sp
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ORIGINAL = HERE.parent / "frontier" / "trace.py"
spec = importlib.util.spec_from_file_location("frontier_trace", ORIGINAL)
probe = importlib.util.module_from_spec(spec)
spec.loader.exec_module(probe)
original_change = probe.change
original_mutations = probe.mutations


def change(source, module):
    if module == "Protagonist/Initialization":
        return probe.enter(source, "l_Joint_Init_readWriting", "trace_word", [1])
    return original_change(source, module)


def adapted():
    source = probe.TRACE.read_text(encoding="utf8")

    def adjust(old, new):
        nonlocal source
        probe.check(source.count(old) == 1, ("旧验收布局变更", old))
        source = source.replace(old, new)

    adjust("structure Log where", """
def indexOfPage (p : Recheck) := (p.origin.version,p.turn)
abbrev Pick := Nat × Nat × Nat × List (Nat × Nat)

def snapshot (s : Session) : Pick :=
  (s.turn, s.prior.length, s.table.consumed, s.recovery.map indexOfPage)

def expectedPages (s : Session) (v : Nat) : List (Nat × Nat) :=
  let rest := s.recovery.map indexOfPage
  if s.version == v then rest else
  let held := s.table.deferred.map (fun x => indexOfPage x.page)
  ((rest ++ held).mergeSort fun a b => a.1 < b.1 || (a.1 == b.1 && a.2 ≤ b.2)) ++
    (List.range s.turn).map (v, ·)

structure Log where""")
    adjust("picks : Array (Nat × Nat)", "picks : Array Pick")
    adjust("e.picks.push (s.turn, s.prior.length)", "e.picks.push (snapshot s)")
    adjust("s.table.entries.length == seen.words.size",
           "s.table.entries.length + s.table.rejected.length == seen.words.size &&\n"
           "    s.table.entries.all (fun x => seen.words.contains x.writing) &&\n"
           "    s.table.rejected.all (fun x => seen.words.contains x.val)")
    adjust("""  let backlog := (old.map fun p =>
    if same then p.prior.length else (p.table.decks.map Prod.fst).eraseDups.length).getD 0
  let expected := (Array.range work).map fun i => (oldTurn + (i-backlog),backlog-i)
  let readdress := log.picks != expected || s.turn != oldTurn + (work-backlog) ||
    s.prior.length != backlog-work""", """  let strings := (old.map fun p =>
    if same then p.prior.length else (p.table.decks.map Prod.fst).eraseDups.length).getD 0
  let rows := (old.map fun p => expectedPages p s.version).getD []
  let consumed := if same then (old.map fun p => p.table.consumed).getD 0 else 0
  let backlog := strings + rows.length
  let expect := fun i : Nat =>
    (oldTurn + (i-backlog),strings-i,consumed + min backlog i,rows.drop (i-strings))
  let expected := (Array.range work).map expect
  let readdress := log.picks != expected || snapshot s != expect work""")
    adjust("for st in d.states do", "for st in d.ordered do")
    adjust('("pending",toJson s.prior.length)',
           '("pending",toJson (s.prior.length + s.recovery.length)),\n'
           '    ("strings",toJson s.prior.length),("rechecks",toJson s.recovery.length),\n'
           '    ("consumed",toJson s.table.consumed)')
    return source


def cases():
    """对同一批真实对象另外链接单次交互及原串正负样例。"""
    root = probe.ROOT
    rsp = probe.EXE.with_suffix(".exe.rsp").read_text(encoding="utf8").splitlines()
    probe.check("Main.c.o" in rsp.pop(0), "入口链接布局变化")
    with TemporaryDirectory(dir=HERE) as folder:
        dest = Path(folder)
        link = dest / "cases.rsp"
        link.write_text("\n".join(rsp) + "\n", encoding="utf8")
        c = dest / "cases.c"
        binary = dest / "cases.exe"
        sp.run(["lean", "-R", HERE, "-c", c, HERE / "ScheduleCases.lean"],
               cwd=root, check=True, env=dict(probe.os.environ, LEAN_PATH=str(probe.BUILD/"lib/lean")))
        sp.run(["leanc", "-O2", "-o", binary, c, "@" + str(link)], cwd=root, check=True)
        sp.run([binary], cwd=root, check=True, timeout=180)


def mutations(binary, data):
    """旧负测的第六条消息后已无兄弟。额外取同一模块三席实录的第九条。

    旧脚本及其失败保持原样。新夹具必须仍通过原有四项污染检查，
    输出逐字节相等的前提和独立故障检测条件均由原脚本核验。
    """
    sample = HERE.parent / "fixtures/same.json"
    truth = json.loads(sample.read_bytes())
    start = json.loads(data.splitlines()[0])
    start["views"] = [dict(v, seat=old["seat"], messages=v["messages"][:9])
                      for v, old in zip(truth["views"], start["views"], strict=True)]
    addition = dict(start, op="append", version=1, work=1)
    observed = probe.wire(start) + probe.wire(addition)
    clean = probe.collect(binary, "FS/joint/9", observed, probe.Counter())
    faults = original_mutations(binary, observed)
    expected = clean["rows"][1]["nodes"]
    missing = faults["drop"]["observed"]["nodes"]
    probe.check(expected == missing + 1, ("未恰好移除一个真实兄弟", expected, missing))
    print("FS/joint/9", expected, missing, {k:v["detected"] for k,v in faults.items()}, flush=True)
    return dict(sample=probe.sha(sample.read_bytes()), clean=clean, faults=faults)


def main():
    with TemporaryDirectory(dir=HERE) as folder:
        source = adapted()
        probe.HERE = HERE
        probe.TRACE = Path(folder) / "ScheduleTrace.lean"
        probe.TRACE.write_text(source, encoding="utf8")
        probe.change = change
        probe.mutations = mutations
        probe.main()
        cases()


if __name__ == "__main__":
    main()
