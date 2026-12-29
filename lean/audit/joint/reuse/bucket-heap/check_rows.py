"""对照字段位置、首次触及列表节点及输入行共享。仅在验收进程读取指针。"""
from collections import Counter
import subprocess as sp
import tempfile
from pathlib import Path

from measure_heap import check, controls, reference, sha, here, root, summarize

EXE = "8edf66f5b7131a7595deb9fecb9d89b143eb376ecbfaf76179f8aafde56997f7"
EXTRA = r"""
/* 与 walk 同一地址表。查询不插入，也不输出地址。 */
static int touched(lean_object *x) {
    unsigned i = ((uintptr_t)x >> 3) * 11400714819323198485ull >> 41;
    while (visited[i]) {
        if (visited[i] == x) return 1;
        i = (i+1) & (CAP-1);
    }
    return 0;
}

static lean_object *next_row(lean_object *x) {
    if (lean_is_scalar(x) || !lean_is_ctor(x) || lean_ctor_num_objs(x)!=2) abort();
    return lean_ctor_get(x,1);
}

lean_object *cost_rows(lean_object *x, lean_object *y, lean_object *world) {
    if (sizeof(void*)!=8 || sizeof(lean_object)!=8) abort();
    uint64_t n=0, shared=0;
    while (!lean_is_scalar(y)) {
        if (touched(y)) ++n;
        if (x == y) ++shared;
        y = next_row(y);
        if (!lean_is_scalar(x)) x = next_row(x);
    }
    if (n >= (1ull<<32) || shared >= (1ull<<32)) abort();
    return lean_io_result_mk_ok(lean_box_uint64((shared<<32) + n));
}
"""


def source(file, expected):
    raw = file.read_bytes().replace(b"\r\n", b"\n")
    check(sha(raw) == expected, file.name)
    return raw.decode()


def probe():
    lean = source(here/"Profile.lean","f7c09fd83eefcc795c3d8aff75302bc9b581f43d7a85da1ca456a9ab643568be")
    heap = source(here.parent/"edge-cost/Heap.c","8271fa3be3bd544ecb016285723c8cdba01518fd36bbbdfd434ab7c99797d706")
    lean = lean.replace("def account :", """@[extern "cost_rows"] opaque inspectRows (x y : @& Row) : IO UInt64

def account :""")
    lean = lean.replace("    let row ← visit after.now", """    let z ← inspectRows before.now after.now
    IO.eprintln s!"rows {before.now.length} {z}"
    let row ← visit after.now""")
    exe = root/".lake/build/bin/protagonist.exe"
    check(sha(exe.read_bytes()) == EXE, "程序摘要")
    rsp = exe.with_suffix(".exe.rsp").read_text().splitlines()
    check("Main.c.o" in rsp[0] and sum("Main.c.o" in line for line in rsp)==1, "主入口")
    with tempfile.TemporaryDirectory(dir=root/".lake") as folder:
        tmp = Path(folder)
        (tmp/"Profile.lean").write_text(lean, encoding="utf8")
        (tmp/"Heap.c").write_text(heap + EXTRA, encoding="utf8")
        (tmp/"probe.rsp").write_text("\n".join(rsp[1:])+"\n")
        sp.run(["lake","-f","protagonist.toml","env","lean","-R",tmp,"-c",tmp/"Profile.c",
                tmp/"Profile.lean"],cwd=root,check=True)
        sp.run(["leanc","-O2","-o",tmp/"probe.exe",tmp/"Profile.c",tmp/"Heap.c",
                "@"+str(tmp/"probe.rsp")],cwd=root,check=True)
        p = sp.run([tmp/"probe.exe"],input=b"".join(controls()[1]),capture_output=True,
                   timeout=180,check=True)
        check(p.stdout=="".join(reference()[1]["lines"]).encode(), "回复")
        return p.stderr.decode().splitlines()


def verify(lines):
    totals = Counter()
    lengths = Counter()
    part = Counter()
    for i,line in enumerate(lines):
        if not line.startswith("exec "):
            continue
        tag, b, word = lines[i-1].split()
        check(tag=="rows", "缺行")
        a, k, _, _, size = map(int,line.split()[1:6])
        b = int(b)
        shared, seen = divmod(int(word), 1<<32)
        check(0 <= seen <= a and size == 24*(a-seen), "行节点与首次触及数不符")
        check(0 <= shared <= min(a,b), "共享位置越界")
        if a == b:
            check(shared <= k, "同指针不满足完整相等")
        lengths[b,a] += 1
        part[seen,shared] += 1
        totals.update(fields=a, seen=seen, shared=shared, bytes=size,
                      equal=int(a==b), empty=int(k==0), full=int(a==b==k),
                      eligible=k if a==b else 0)
    print("lengths", sorted(lengths.items()))
    print("seen/shared",sorted(part.items()))
    print(dict(totals))
    check(sum(lengths.values())==6488==sum(l.startswith("rows ") for l in lines), "漏项")
    summarize([l for l in lines if not l.startswith("rows ")])


if __name__ == "__main__":
    verify(probe())
