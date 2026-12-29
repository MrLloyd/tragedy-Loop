"""在本树复用只读分桶验收函数。新版本独立锁定，不跳过任何旧根。"""
import ast
import contextlib
import hashlib
import io
import json
from pathlib import Path
import re
import runpy

here = Path(__file__).resolve().parent
tests = here.parent
prior = tests / "bucket-chain"


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check(ok, msg):
    if not ok:
        raise RuntimeError(msg)


def lock(file, expected):
    check(sha(file) == expected, f"{file.name} 摘要不符 {sha(file)}")


lock(prior / "check.py", "440b77f63311f9f331b740815cf068cb64fd33090a356eedae451f3add474902")
lock(prior / "results.txt", "c518b53841bdb8a06f29f33af765849d92401459d6307fafd70a27feb73f8475")
lock(prior / "Bridge.lean", "c89f0c19acbae54158f7267c098fe72699f3e033bc7658bcb5cc9ada0572276a")
legacy = runpy.run_path(str(prior / "check.py"))
run, lean, exe = (legacy[k] for k in ("run", "lean", "exe"))
baseline = (prior / "results.txt").read_text("utf8")
old_step = "7755cbed831d9ca60fa23eff61f379bec306e56b3c2d4fee325396c9d9b430b1"
new_step = "20528eb481449981d671651847f0881271998fd89b30712e39028536c2d899d4"
old_exe = "8edf66f5b7131a7595deb9fecb9d89b143eb376ecbfaf76179f8aafde56997f7"
new_exe = "c8def8d5b8defac6180a5eefdc5bb33ca1629d263e091f6724bf5586f7720f23"


def aggregate(mapping):
    return hashlib.sha256(json.dumps(mapping, sort_keys=True).encode()).hexdigest()


def sources():
    version = run("lean", "--version").strip()
    check(version == baseline.splitlines()[0], version)
    print(version)
    base = json.loads((tests / "lock.json").read_bytes())
    edge = (tests / "edge-bench/bench.py").read_text("utf8")
    base.update(ast.literal_eval(re.search(r"(?ms)^CHANGES = (\{.*?^\})", edge)[1]))
    expected = {k: v for k, v in base.items() if not k.startswith("audit/")}
    step = "Protagonist/StepReuse.lean"
    expected[step] = old_step
    check(f"源码及配置 447 {aggregate(expected)}\n候选 {old_exe}\n" in baseline, "旧锁不符")
    print("分桶", aggregate(expected), old_step, old_exe)
    expected[step] = new_step
    actual = {p.as_posix(): sha(p) for d in "Protagonist Calculus Space Finite Rules".split()
              for p in Path(d).rglob("*.lean")}
    actual["protagonist.toml"] = sha(Path("protagonist.toml"))
    check(actual == expected, sorted(k for k in actual.keys() | expected.keys()
                                     if actual.get(k) != expected.get(k)))
    print("后缀", len(actual), aggregate(actual), new_step, new_exe)
    lock(exe, new_exe)
    release = json.loads((tests.parent / "release.json").read_bytes())[exe.name]
    check(new_exe != release, "正式发布边界变化")
    print("正式", release)
    for name, digest in re.findall(r"(?m)^(\w+) 完整通过 ([a-f0-9]{64})", baseline):
        lock(tests / (name + ".lean"), digest)
    lock(tests / "SuffixCheck.lean", "78c069e03aec7863b66a869dc56f431cbc2be5b5831c68c834b6dacedd0f915a")
    lock(tests / "StepCheck.lean", "acd4794513090b51f183555bd725cb94f1de8ece27d1bc46694fe9e45f451751")
    lock(tests / "TraversalCheck.lean", "b8f662f1f34eb95f2a14b184a6821c1d69f460d049e0ae546b95c2ee19822721")


def verify(records, expected):
    entries = re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", records)
    check([k for k, _ in entries] == expected, ("根序列", entries))
    union = set()
    for name, values in entries:
        if values:
            union.update(re.split(r",\s*", values))
            check(union <= {"propext", "Classical.choice", "Quot.sound"}, (name, values))
    print("根数", len(entries), "传递公理并集", sorted(union))


def certificates():
    buf = io.StringIO()
    with contextlib.redirect_stdout(buf):
        legacy["certificates"]()
    # 旧记录的文件摘要行删过行末空格。根区保留逐字比较。
    header, records = buf.getvalue().split("141 根，", 1)
    current = re.sub(r" +\n", "\n", header) + "141 根，" + records
    print(current.rstrip())
    old = baseline[baseline.index("InitProtocol 完整通过"):].rstrip()
    if current.rstrip() != old:
        import difflib
        raise RuntimeError("\n".join(difflib.unified_diff(old.splitlines(), current.splitlines())))
    names = re.findall(r"(?m)^'([^']+)' ", old)
    check(len(set(names)) == len(names) == 141, "旧根数")
    verify(current, names)
    print("旧链全部类型及公理逐字相同")
    supplemental(names)


def supplemental(names):
    suffix = run(*lean, tests / "SuffixCheck.lean")
    check("行后缀、旧日志和错误检查通过" in suffix, suffix)
    print(suffix.rstrip())
    sr = "Joint.StepReuse."
    extra = ["Rule.V.dec", "Rule.V.decs", "Rule.instDecidableEqTy"]
    extra += [sr + "Suffix." + n for n in "select mismatch longest value shape rebuild_eq".split()]
    extra += [sr + n for n in ("adapt_eq Cell.valid missCell_eq request_eq afterScope "
                               "committedScope resumedScope onceScope").split()]
    verify(suffix, extra)
    check(len(set(names + extra)) == 154, "后缀根重叠异常")
    proof = here / "Proof.lean"
    print("补证", sha(proof))
    roots = ["Audit.SuffixChain." + n for n in "balance requested uniqueCut distinctSlot".split()]
    roots += ["Std.DHashMap.get?_insert", sr + "instDecidableEqKey", sr + "Suffix.Cut.mk", sr + "missCell_eq", sr + "request_eq"]
    source = proof.read_text("utf8") + "\nset_option pp.proofs true\nset_option pp.maxSteps 1000000\n"
    source += "\n".join(f"#check {r}\n#print axioms {r}" for r in roots)
    report = run(*lean, "--stdin", data=source.encode())
    print(report.rstrip())
    verify(report, roots)
    check("⋯" not in report, "输运证明仍有省略")



def generated():
    legacy["generated"]()
    files = {}
    for name, digest in {
        "Main": "8062659e3bfdd090ef35caf0fe8721c646f3c9bc41e830b9ae40e158c65a25e6",
        "Protocol": "3214c4ebe94b54e63dbe6fe3b914951f95e63505a894374be541ee7be54da997",
        "Schedule": "ffaf79018f2b9894af34a113367dadee1ca296cb99342da20dd4f006e2bd5448",
        "StepTraversal": "cd65a9b4e7c709cad9aff3fc3f9653414445202494266f835075cabba0b4e17c",
        "StepReuse": "c7a7ff536812f058f03affa8594e0566e4563010c3a2c18f7bba0119d859b56c",
    }.items():
        src = (legacy["build"] / "ir/Protagonist" / (name + ".c")).read_text("utf8")
        check(hashlib.sha256(src.encode()).hexdigest() == digest, "生成 C 变化 " + name)
        print(name + ".c", digest)
        files[name] = src

    def body(name, symbol):
        return re.search(r"^LEAN_EXPORT [^;\n]+ l_Joint_" + symbol +
                         r"\([^;\n]*\)\s*\{([\s\S]*?)(?=^LEAN_EXPORT|\Z)", files[name], re.M)[1]

    def ordered(f, *markers):
        pos = 0
        for marker in markers:
            pos = f.index(marker, pos) + len(marker)

    for caller, targets in {
        "run___lambda__1": ["Session_advance"], "advance": ["Session_one"],
        "workItem": ["Session_visit", "Session_priorItem"], "visit": ["Session_dispatch"],
        "dispatch": ["Session_rooted"], "priorItem": ["StepReuse_Traversal_full"],
        "rooted": ["StepReuse_Traversal_hint", "StepReuse_Traversal_full"]
    }.items():
        for t in targets:
            check("= l_Joint_" + t + "(" in body("Schedule", "Session_" + caller), caller + t)
    for route, visit, loop, args in [
        ("hint", "prompt", "first", "x_38, x_40"), ("full", "trees", "allRows", "x_61, x_64")
    ]:
        def trav(sym):
            return body("StepTraversal", "StepReuse_Traversal_" + sym)
        check("= l_Joint_StepReuse_Traversal_" + visit + "(" in trav(route), route)
        for sym in [visit, visit + "___lambda__2"]:
            check(trav(sym).count("= l_Joint_StepReuse_Traversal_ask(") == 1, sym)
        ordered(trav(visit), visit + "___lambda__2___boxed", "Traversal_" + loop + "(", args)
        check((trav(loop).index("lean_apply_3(x_5") < trav(loop).index("Traversal_" + loop + "("))
              == (loop == "first"), loop)
    step = lambda sym: body("StepReuse", "StepReuse_" + sym)
    lookup = step("lookup")
    ordered(lookup, "lean_ctor_get(x_4, 1)", "goto block_65;", "goto block_65;",
            "block_65:", "lean_ctor_get(x_4, 0)")
    req = step("request")
    ordered(req, "x_7 = l_Joint_StepReuse_lookup(", "if (lean_obj_tag(x_7) == 0)",
            "x_8 = l_Joint_StepReuse_original(x_6)", "x_9 = l_Joint_StepReuse_adapt(x_6, x_8)",
            "lean_ctor_set(x_11, 1, x_9)", "lean_ctor_set(x_38, 1, x_9)",
            "x_95 = lean_ctor_get(x_7, 0)", "lean_ctor_set(x_97, 1, x_95)")
    check(req.count("StepReuse_adapt(") == 1 and "missCell" not in req, "重复适配")
    orig = step("original")
    check(orig.count("Machine_execute(") == orig.count("Machine_normalize(") == 1, "求值调用点")
    ordered(step("adapt"), "lean_obj_tag(x_1)", "return x_2;", "lean_obj_tag(x_2)", "return x_2;",
            "!lean_is_exclusive(x_2)", "Suffix_rebuild(", "return x_2;", "else", "Suffix_rebuild(")
    sel = step("Suffix_select")
    ordered(sel, "Suffix_select(x_7, x_9)", "return x_11;", "if (x_14 == 0)",
            "instDecidableEqProd", "instDecidableEqProd", "if (x_65 == 0)", "instDecidableEqProd")
    check(sel.count("Suffix_select(") == 1 and not re.search("reverse|length|Bucket", sel), "行遍历")
    for ty in ["instDecidableEqString", "Rule_instDecidableEqV"]:
        check("lean_alloc_closure((void*)(l_" + ty + "___boxed)" in files["StepReuse"], ty)
    reb = step("Suffix_rebuild")
    ordered(reb, "Suffix_select(", "return x_2;", "if (x_9 == 0)", "return x_2;", "List_getLast")
    check(reb.count("List_getLast") == reb.count("Suffix_select(") == 1, "重扫")
    for event, state in [(16, 2), (26, 2), (36, 40)]:
        ordered(reb, f"lean_ctor_set(x_{event}, 2, x_10)", "List_appendTR",
                f"lean_ctor_set(x_{state}, 0, x_10)")
    print("调度、四处请求、双缺分支、判等、行与格票共值检查通过")


def isolation():
    # 相同初见，清空一席消息使输入越过受理边界。被拒绝的请求不能破坏旧游标。
    views = json.loads((tests.parent / "fixtures/spent.json").read_bytes())["views"]
    cols = [dict(v, seat=str(i)) for i, v in enumerate(views)]
    base = dict(op="open", audience="joint", views=cols, authorized=True, work=1)
    more = dict(op="more", work=1, version=1)
    missing = dict(cols[0])
    missing.pop("seat")
    rows = [base, {k: v for k, v in base.items() if k != "authorized"},
            dict(base, views=[missing, *cols[1:]]), dict(base, choiceGroups=[[1, 0]]),
            dict(base, choiceGroups=[[0, 1, 0]]), dict(more, views=cols),
            dict(base, views=[*cols[:2], dict(cols[2], messages=[])]), more, more]

    def send(xs):
        data = "".join(json.dumps(x, ensure_ascii=False) + "\n" for x in xs)
        return run(exe, data=data.encode()).splitlines()

    out = send(rows)
    replies = [json.loads(x) for x in out]
    check([x["status"] for x in replies] ==
          ["partial"] + ["invalid"] * 5 + ["outOfScope", "partial", "partial"], replies)
    check(all(x["version"] == 1 for x in replies), "拒绝时版本漂移")
    check([out[0], *out[-2:]] == send([base, more, more]), "拒绝后答复字串漂移")
    print("独立协议 9/3 行，缺许可、缺席号、错宽、错列和、越权字段、域外及继续通过")


if __name__ == "__main__":
    sources()
    generated()
    legacy["protocol"]()
    isolation()
    legacy["native"]()
    for case in ["StepCheck", "TraversalCheck"]:
        print(run(*lean, tests / (case + ".lean")).strip().splitlines()[-1])
    certificates()
    print("隔离复验完成，未启用")
