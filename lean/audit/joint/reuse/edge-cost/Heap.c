/* 只读堆图。按对象地址去重，不触碰引用计数，不用于业务查询。
   只统计构造器头和指针、数组已用部分、字符串内容，跳过其他对象。 */
#include <lean/lean.h>
extern void abort(void);
#define CAP (1u<<23)
static lean_object *visited[CAP];
static unsigned used;

static uint64_t walk(lean_object *x) {
    if (lean_is_scalar(x)) return 0;
    unsigned i = ((uintptr_t)x >> 3) * 11400714819323198485ull >> 41;
    while (visited[i]) {
        if (visited[i] == x) return 0;
        i = (i+1) & (CAP-1);
    }
    if (++used >= CAP*3/4) abort();
    visited[i] = x;
    uint64_t bytes = sizeof(lean_object);
    if (lean_is_ctor(x)) {
        for (unsigned j=0;j<lean_ctor_num_objs(x);j++)
            bytes+=sizeof(void*)+walk(lean_ctor_get(x,j));
    } else if (lean_is_array(x)) {
        for (size_t j=0;j<lean_array_size(x);j++)
            bytes+=sizeof(void*)+walk(lean_array_uget(x,j));
    } else if (lean_is_string(x)) {
        bytes+=lean_string_size(x);
    }
    return bytes;
}

lean_object *cost_walk(lean_object *x, lean_object *world) {
    return lean_io_result_mk_ok(lean_box_uint64(walk(x)));
}
