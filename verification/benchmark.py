"""公开稳定的基准输入，计时与 Python 内存采样分开。"""

import platform
import sys
import tracemalloc
from statistics import median
from time import perf_counter_ns

from forward.engine import enabled, pick, replay, step, successors
from forward.values import H, J

from .inputs import example, run_path


def measure(name, fn, expected, repeats):
    def check():
        if fn() != expected:
            raise ValueError(f"{name} 结果与基准不一致")

    check()
    elapsed = []
    for _ in range(repeats):
        start = perf_counter_ns()
        actual = fn()
        elapsed.append(perf_counter_ns() - start)
        if actual != expected:
            raise ValueError(name)
    tracemalloc.start()
    try:
        check()
        peak = tracemalloc.get_traced_memory()[1]
    finally:
        tracemalloc.stop()
    print(f"|{name}|{repeats}|{median(elapsed) / 1e6:.3f}|{peak / 1024:.1f}|")


def main():
    print("# FS 本地基准\n")
    print(platform.platform(), platform.machine(), platform.processor(), sys.version.split()[0])
    start = replay(example("FS", 1), [pick(H, 0), pick(H, "一致放弃")])
    opts = tuple(enabled(start))
    if len(opts) != 36:
        raise ValueError(len(opts))
    baseline = tuple((l, *step(start, l)) for l in opts)
    full = run_path("FS", 1)
    labels = tuple(e.label for e in full.log if e.label.kind != "τ")
    print(
        "\n使用同一份开放决战的 FS 制作表。前三项用首次商议一致放弃后的 36 项题域，第四项按整场输入重放。"
    )
    print(
        "耗时为预热后中位数，峰值为单次调用 tracemalloc 跟踪的新增 Python 分配，不含解释器常驻开销。\n"
    )
    print("|操作|次数|毫秒|峰值 KiB|\n|---|---:|---:|---:|")
    measure("单步", lambda: step(start, opts[0]), baseline[0][1:], 50)
    measure("只取首个后继", lambda: next(successors(start)), baseline[0], 50)
    measure("全部 36 个后继", lambda: tuple(successors(start)), baseline, 10)
    measure("整场重放", lambda: replay(example("FS", 1), labels), full, 10)
    print(f"\n完整重放 {len(full.log)} 步。另测首次放牌合法标签数，不创建后继状态。\n")
    placing = replay(example("FS", 1), [pick(H, 0), pick(H, "未一致"), pick({J}, "结束")])
    print("|操作|次数|毫秒|峰值 KiB|\n|---|---:|---:|---:|")
    measure("枚举 40,320 个放牌标签", lambda: sum(1 for _ in enabled(placing)), 40320, 3)


if __name__ == "__main__":
    main()
