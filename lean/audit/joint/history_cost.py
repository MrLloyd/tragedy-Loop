"""在相同进程、请求和额度下计时。历史基线仅存数据，禁止从重建后的程序补造。"""
import ctypes
from ctypes.wintypes import HANDLE, DWORD
import json
import platform
import subprocess
import time
from clean import HERE, LEAN, sha
from bench import Memory

def measure():
    native = LEAN / ".lake/build/bin/protagonist.exe"
    example = HERE / "example.jsonl"
    memory = ctypes.WinDLL("psapi", use_last_error=True).GetProcessMemoryInfo
    memory.argtypes = HANDLE, ctypes.POINTER(Memory), DWORD
    rows = []
    start = time.perf_counter_ns()
    with subprocess.Popen([native], stdin=subprocess.PIPE, stdout=subprocess.PIPE) as p:
        for line in example.read_bytes().splitlines():
            p.stdin.write(line + b"\n")
            p.stdin.flush()
            reply = json.loads(p.stdout.readline())
            now = time.perf_counter_ns()
            assert reply["status"] == "partial" and reply["complete"] is False
            rows.append(dict(op=json.loads(line)["op"], ns=now-start, keys=[r["key"] for r in reply["results"]]))
            start = time.perf_counter_ns()
        p.stdin.close()
        assert p.wait(timeout=20) == 0
        m = Memory()
        m.cb = ctypes.sizeof(m)
        if not memory(HANDLE(int(p._handle)), ctypes.byref(m), m.cb):
            raise ctypes.WinError(ctypes.get_last_error())
    assert rows[0]["keys"] and (rows[1]["keys"] or rows[2]["keys"])
    return {"主机": platform.processor(), "系统": platform.platform(), "程序": sha(native),
            "请求": sha(example), "峰值字节": m.peak, "逐次": rows}

if __name__ == "__main__":
    print(json.dumps(measure(), ensure_ascii=False, indent=2))
