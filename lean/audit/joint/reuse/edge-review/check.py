"""从仓库根目录运行。只执行本树的隔离验收，--full 加跑长证书及既有专项。"""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

lean = Path(__file__).resolve().parents[4]
os.chdir(lean)
tests = Path("audit/joint/reuse")
build = Path(".lake/build")
exe = build / "bin/protagonist.exe"
lake = ["lake", "-f", "protagonist.toml"]
os.environ["TEMP"] = os.environ["TMP"] = str(lean)


def require(condition, msg):
    if not condition:
        raise RuntimeError(msg)


def run(*args, data=None):
    return subprocess.run(args, input=data, check=True, stdout=subprocess.PIPE).stdout.decode("utf8")


def protocol():
    base = json.loads(Path("audit/joint/example.jsonl").read_bytes().splitlines()[0])
    views = json.loads(Path("audit/joint/fixtures/spent.json").read_bytes())["views"]
    joint = dict(op="open", audience="joint", work=1, authorized=True,
                 views=[dict(v, seat=str(i)) for i, v in enumerate(views)])
    more = dict(op="more", version=1, work=1)
    app = dict(base, op="append", version=1)
    requests = [
        base, dict(joint, mode="temporary"), dict(app, mode="temporary", authorized=True),
        app, more, dict(more, version=2), dict(joint, authorized=False),
        dict(joint, views=joint["views"][::-1]), dict(joint, views=views),
        dict(joint, choiceGroups=[[0, 0, 0]]), joint,
        dict(joint, op="append", version=3, authorized=False),
        dict(more, version=3, authorized=True), dict(more, version=3), base,
    ]
    def send(rows):
        data = "".join(json.dumps(x, ensure_ascii=False) + "\n" for x in rows).encode()
        return [json.loads(line) for line in run(exe, data=data).splitlines()]
    replies = send(requests)
    invalid = lambda v: ("invalid", v)
    part = lambda v: ("partial", v)
    expected = [part(1), part(None), part(None), part(2), invalid(2), part(2),
                *([invalid(2)] * 4), part(3), invalid(3), invalid(3), part(3), part(4)]
    got = [(r["status"], r["version"]) for r in replies]
    require(got == expected, got)
    require(all(replies[i]["temporary"] for i in [1, 2]), "临查丢失标记")
    control = send([base, app, dict(more, version=2), joint, dict(more, version=3), base])
    require(control == [replies[i] for i in [0, 3, 5, 10, 13, 14]], "临查或拒绝改变正常响应")
    require(all(not r["results"] for r in replies if r["status"] == "invalid"), "拒绝泄露")
    print("候选进程 15 行与独立 6 行对照通过")


def inspect_c():
    # 限 4.19.0 当前生成布局。静态检查不能替代分支及闭包人工核查。
    def read(name):
        return (build / "ir/Protagonist" / (name + ".c")).read_text(encoding="utf8")
    def body(src, name):
        return re.search(r"^LEAN_EXPORT [^\n;]+ l_Joint_" + name +
                         r"\([^;\n]*\)\s*\{([\s\S]*?)(?=^LEAN_EXPORT|\Z)", src, re.M)[1]
    s, t, r = map(read, ["Schedule", "StepTraversal", "StepReuse"])
    for src, caller, callee in [(s, "Session_one", "Session_workItem"),
                                (s, "Session_visit", "Init_fetch"),
                                (t, "StepReuse_Traversal_ask", "StepReuse_request"),
                                (r, "StepReuse_request", "StepReuse_original")]:
        require(body(src, caller).count("= l_Joint_" + callee + "(") == 1, caller)
    for name in ["first", "allRows"]:
        f = body(t, "StepReuse_Traversal_" + name)
        require(re.findall(r"lean_apply_\d+\(x_\d+", f) == ["lean_apply_3(x_5"], name)
    for name in ["one", "workItem", "visit", "dispatch", "rooted", "priorItem"]:
        require(not re.search(r"= l_Joint_(search|forest|Session_batch|Session_page)\(",
                              body(s, "Session_" + name)), name)
    print("生成 C 的单步调用点和回调参数通过")


def proof(args, data=None):
    proc = subprocess.run([*lake, "env", "lean", *args], input=data, stdout=subprocess.PIPE)
    out = proc.stdout.decode("utf8")
    if proc.returncode:
        print(out[-3500:])
        proc.check_returncode()
    roots = re.findall(r"depends on axioms:\s*\[([^\]]*)\]", out)
    for row in roots:
        require(set(re.split(r",\s*", row)) <= {"propext", "Classical.choice", "Quot.sound"}, row)
    require("sorryAx" not in out, "证明未闭合")
    print(args[-1], "有公理依赖的根", len(roots))
    for line in out.splitlines():
        if "通过" in line:
            print(line)


def measure(folder, rsp, c, reference):
    # 仅给验收程序链接临时计数对象，不改 Lake 生成文件或候选程序。
    src = (build / "ir/Protagonist/StepReuse.c").read_text(encoding="utf8")
    src = ("extern int _write(int, const void *, unsigned);\n"
           "static void edge_event(char c) { _write(2, &c, 1); }\n") + src
    src, n = re.subn(r"(LEAN_EXPORT lean_object\* l_Joint_StepReuse_request\([^\n;]*\) \{)",
                     r"\1" + "\n" + "edge_event(!x_2 ? '!' : (lean_obj_tag(x_6) ? 'e' : 'n'));", src)
    require(n == 1, "请求函数布局变化")
    for fn, event in [("normalize", "N"), ("execute", "E")]:
        src, n = re.subn(r"(?m)^x_\d+ = l_Rule_Machine_" + fn + r"\(",
                         lambda m: f"edge_event('{event}');\n" + m[0], src)
        require(n == 1, fn)
    instrument = folder / "count.c"
    instrument.write_text(src, encoding="utf8")
    lines = [line for line in rsp[1:] if b"StepReuse.c.o" not in line]
    require(len(lines) == len(rsp) - 2, "单步对象不唯一")
    link = folder / "count.rsp"
    link.write_bytes(b"\n".join(lines) + b"\n")
    binary = folder / "measure.exe"
    subprocess.run(["leanc", "-O2", "-o", binary, c, instrument, "@" + str(link)], check=True)
    p = subprocess.run([binary], capture_output=True, check=True)
    require(p.stdout.decode("utf8") == reference, "插桩改变验收结果")
    events = re.search(r"(?m)^PF=([neNE]+)", reference)[1]
    measured = p.stderr.decode("ascii")
    require(measured.startswith(events) and measured[len(events)] in "ne", "实调与票不符")
    require("!" not in measured, "出现未验证范围")
    print("P、F 顺序吻合，正规化实调", events.count("N"), "执行实调", events.count("E"))


def bridge():
    # 保留原命题和证明体，合并导入，在内存中检查组合结论。
    parts = ["import Protagonist.Projection"]
    for name in ["SessionCheck", "IntakeCheck", "GrantCheck"]:
        parts.extend(line for line in (tests / (name + ".lean")).read_text(encoding="utf8").splitlines()
                     if not line.startswith("import "))
    parts.append(r"""
open Joint Lean Audit.SessionCheck
theorem accepted_install {q v xs s j}
    (a : intake j = .ok (.accepted q)) (b : Session.start q v xs = .ok s)
    (old : ∀ x ∈ xs, Anchored q x) :
    ∃ g : s.plan.Grant, installGrant j s = .ok {s with table := {grant := some g}} ∧
      Joint.permission j = .ok g.val ∧
      Session.Covered {s with table := {grant := some g}} := by
  have h : Authorized j s.plan.q := by
    rw [(start_query b).1]
    exact Audit.Intake.accepted a
  obtain ⟨g,ok,p⟩ := install_ok h
  have c := (Session.start_covered old b).1
  exact ⟨g,ok,p,c.ready,c.sound,c.prior,c.past⟩

theorem many {s t : Session} (c : s.Covered) (h : Batches s t) :
    t.Covered ∧ t.plan = s.plan ∧ t.version = s.version ∧
      ∀ k, ∃ u : StepReuse.Trial (s.plan.scope s.version s.table.grant),
        snap t = ⟨s.plan,s.version,s.table.grant,u⟩ ∧
        ∃ n, StepReuse.Chain k s.table.trial n u ∧
          n ≤ (if (StepReuse.lookup s.table.trial k).isSome then 0 else 1) := by
  refine ⟨?_,?_,?_,real_chain (batches_link h).1⟩
  all_goals
    induction h with
    | nil => first | exact c | rfl
    | step ok _ ih =>
      obtain ⟨cc,p,v,_⟩ := Session.run_covered c ok
      first | exact ih cc | exact (ih cc).trans p | exact (ih cc).trans v

#print axioms accepted_install
#print axioms many
#print axioms forest_complete
#print axioms universal_iff
#print axioms batch_ok
#print axioms Session.append_covered
#print axioms Session.advance_add
#print axioms Session.pending_iff
#print axioms Session.page_eventually
#print axioms Session.history_union_iff
#print axioms Session.key_union_iff
#print axioms per_history
#print axioms report_iff
""")
    proof(["--stdin"], "\n".join(parts).encode())


def main():
    full = "--full" in sys.argv
    targets = ["protagonist", "continuationCases"]
    if full:
        targets += ["Protagonist.Fairness", "Protagonist.Projection"]
    subprocess.run([*lake, "build", *targets], check=True)
    digest = hashlib.sha256(exe.read_bytes()).hexdigest()
    print(digest)
    require(digest == "6a6296567f5fdd842039e037eaf298e6f7131ec29afec6de1fffceee4aa169c3",
            "候选摘要变化，请先重新审查")
    inspect_c()
    protocol()
    rsp = (build / "bin/continuationCases.exe.rsp").read_bytes().splitlines()
    require(b"Continuation.c.o" in rsp[0], "链接输入布局变化")
    with tempfile.TemporaryDirectory(dir=".lake", prefix="edge-") as temp:
        folder = Path(temp).relative_to(lean) if Path(temp).is_absolute() else Path(temp)
        link = folder / "audit.rsp"
        link.write_bytes(b"\n".join(rsp[1:]) + b"\n")
        names = ["EdgeReview"] + (["FamilyCheck", "InitCheck", "SessionCheck"] if full else [])
        for name in names:
            c, binary = folder / (name + ".c"), folder / (name + ".exe")
            proof(["-c", c, tests / (name + ".lean")])
            subprocess.run(["leanc", "-O2", "-o", binary, c, "@" + str(link)], check=True)
            result = run(binary)
            print("\n".join(line for line in result.splitlines() if not line.startswith("PF=")))
            if name == "EdgeReview":
                measure(folder, rsp, c, result)
    if full:
        print(run(build / "bin/continuationCases.exe").strip())
        for name in ["IntakeCheck", "GrantCheck", "StepCheck", "TraversalCheck", "InitProtocol"]:
            proof([tests / (name + ".lean")])
        bridge()


if __name__ == "__main__":
    main()
