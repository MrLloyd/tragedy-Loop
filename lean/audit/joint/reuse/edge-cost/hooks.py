"""限 Lean 4.19.0 已锁定的生成布局，修改的只有临时链接副本。"""
import re

fields = """requests calls getEq putEq getTicks originalTicks putTicks getChainTicks
putChainTicks resizeTicks prettyTicks pretty resize sharedWrites sharedSlots
slots pathTicks rest restTicks forest search""".split()

header = """
extern int _write(int,const void*,unsigned);
extern void abort(void);
typedef unsigned long long Tick;
__declspec(dllimport) int __stdcall QueryPerformanceCounter(Tick*);
__declspec(dllimport) int __stdcall QueryPerformanceFrequency(Tick*);
static Tick stamp(void) { Tick v; QueryPerformanceCounter(&v); return v; }
typedef struct { Tick %s; } Sample;
extern Sample costs[3];
extern Sample *op;
#define other costs[2]
""" % ",".join(fields)

flush = """
Sample costs[3], *op;
static void dump(const unsigned char *bytes, int n) {
    char buf[2048];
    for(int i=0;i<n;i++){
        buf[2*i]='A'+(bytes[i]>>4);
        buf[2*i+1]='A'+(bytes[i]&15);
    }
    _write(2,buf,2*n);
}
static void report(void) {
    Tick freq; QueryPerformanceFrequency(&freq);
    dump((void*)&freq,sizeof freq);
    dump((void*)costs,sizeof costs);
    for(int i=0;i<3;i++) costs[i]=(Sample){0};
}
"""

def change(s, pattern, before="", after="", n=1):
    out, count = re.subn("^" + pattern + ".*$", lambda m: before+"\n"+m[0]+"\n"+after, s, flags=re.M)
    if count != n:
        raise ValueError((pattern, count))
    return out


def timed(s, pattern, field, n=1, after=""):
    return change(s, pattern, "{ Tick t0=stamp();", field+"+=stamp()-t0; "+after+" }", n)


def instrument(name, src):
    s = src.replace("#include <lean/lean.h>", "#include <lean/lean.h>\n"+header)
    if name == "Protocol":
        return change(s.replace(header, header+flush),
                      r"x_6 = l_Joint_request\(", after="report();")
    if name == "StepTraversal":
        s = timed(s, r"x_20 = l_List_lengthTRAux", "other.restTicks", after="other.rest+=lean_unbox(x_20);")
        s = timed(s, r"x_\d+ = l_Joint_StepReuse_Traversal_atSlot\(", "other.pathTicks", 8, "other.slots++;")
        for f in ("forest", "search"):
            s = change(s, "x_5 = l_Joint_"+f+r"\(", "other."+f+"++;")
        return s
    s = change(s, r"x_7 = l_Joint_StepReuse_lookup\(x_1, x_2, x_3, x_4, x_6",
               "if(!x_2) abort(); op=&costs[lean_obj_tag(x_6)]; op->requests++; Tick start=stamp();",
               "op->getTicks+=stamp()-start;")
    s = change(s, r"x_8 = l_Joint_StepReuse_original\(", "start=stamp();",
               "op->originalTicks+=stamp()-start; start=stamp();")
    for f, i in [("normalize",0), ("execute",1)]:
        s = change(s, r"x_\d+ = l_Rule_Machine_"+f+r"\(", f"costs[{i}].calls++;")
    s = change(s, r"x_9 = .*decEqKey.*\(x_6, x_3\);", "op->getEq++;", n=4)
    # 只给 request 以前与本体计数，排除未用的 merge 专门化。
    a, b = s.split("LEAN_EXPORT lean_object* l_Joint_StepReuse_request___boxed(lean_object* x_1",1)
    a = change(a, r"x_7 = .*decEqKey.*\(x_5, x_2\);", "op->putEq++;")
    a = timed(a, r"x_\d+ = .*getCast.*lookup.*lean_box", "op->getChainTicks", 4)
    a = timed(a, r"x_34 = .*contains.*request", "op->putChainTicks", after="if(x_34) abort();")
    a = timed(a, r"x_45 = .*expand.*request", "op->resizeTicks", after="op->resize++;")
    a = change(a, r"x_38 = lean_array_uset", """
if (!lean_is_exclusive(x_18)) {
    op->sharedWrites++; op->sharedSlots+=lean_array_size(x_18);
}""")
    a = change(a, r"return x_(48|51);", "op->putTicks+=stamp()-start;", n=2)
    a = change(a, r"x_\d+ = .*reprLabel", "{ Tick fmt=stamp();", n=6)
    a = change(a, r"x_\d+ = lean_format_pretty", after="op->prettyTicks+=stamp()-fmt; op->pretty++; }", n=6)
    return a+"LEAN_EXPORT lean_object* l_Joint_StepReuse_request___boxed(lean_object* x_1"+b


