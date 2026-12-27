"""有限模板的笛卡尔积。合法性、观察和剧本判同均交给 Lean。"""
import argparse
import copy
from itertools import batched, product
import json
from pathlib import Path
import subprocess
import sys


SOLVER = Path(__file__).resolve().parent / ".lake/build/bin/solver.exe"


def fields_of(template, fields):
    if not isinstance(template, dict) or not isinstance(fields, list):
        raise ValueError("template 须为对象，fields 须为数组")
    domains = {}
    for field in fields:
        if not isinstance(field, dict) or set(field) != {"path", "values"}:
            raise ValueError("每个字段须包含且仅包含 path 和 values")
        path, values = field["path"], field["values"]
        if not isinstance(path, list) or not path or not isinstance(values, list):
            raise ValueError("path 须为非空数组，values 须为数组")
        current = template
        for key in path:
            if isinstance(current, dict) and isinstance(key, str) and key in current:
                current = current[key]
            elif isinstance(current, list) and type(key) is int and 0 <= key < len(current):
                current = current[key]
            else:
                raise ValueError(f"模板路径无效 {path!r}")
        path = tuple(path)
        if any(path[:len(p)] == p or p[:len(path)] == path for p in domains):
            raise ValueError(f"字段路径重复或重叠 {path!r}")
        domains[path] = values
    return domains


def configs(template, domains):
    for values in product(*domains.values()):
        config = copy.deepcopy(template)
        for path, value in zip(domains, values, strict=True):
            current = config
            for key in path[:-1]:
                current = current[key]
            current[path[-1]] = value
        yield config


def scan(request, batch_size, send):
    if not isinstance(request, dict) or set(request) != {
        "template", "fields", "audience", "history", "depth"
    }:
        raise ValueError("请求须含且仅含 template、fields、audience、history、depth")
    if request["audience"] not in ("0", "1", "2", "team"):
        raise ValueError("无效主人公视角")
    depth = request["depth"]
    if type(depth) is not int or depth < 0 or batch_size < 1:
        raise ValueError("depth 须为自然数，批大小须为正整数")
    template = request["template"]
    domains = fields_of(template, request["fields"])
    unique = {}
    submitted = 0
    for batch in batched(configs(template, domains), batch_size):
        reply = send(dict(op="scan", configs=list(batch), audience=request["audience"],
                          history=request["history"], depth=depth))
        if not isinstance(reply, dict):
            raise ValueError("求解器响应须为对象")
        if "error" in reply:
            raise ValueError(f"第 {submitted + 1} 个组合起的批次失败，{reply['error']}")
        keys = reply.get("keys")
        if (reply.get("complete") is not False or not isinstance(keys, list)
                or not all(isinstance(key, str) for key in keys)):
            raise ValueError("求解器未返回有效片段")
        unique.update(dict.fromkeys(keys))
        submitted += len(batch)
    return dict(keys=list(unique), complete=False, submitted=submitted)


def run(request, batch_size):
    with subprocess.Popen([SOLVER], stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                          encoding="utf-8") as proc:
        def send(query):
            proc.stdin.write(json.dumps(query, ensure_ascii=False, allow_nan=False) + "\n")
            proc.stdin.flush()
            line = proc.stdout.readline()
            if not line:
                raise ValueError("求解器未返回响应")
            return json.loads(line)

        result = scan(request, batch_size, send)
    if proc.returncode:
        raise ValueError(f"求解器异常退出，退出码 {proc.returncode}")
    return result


def reject_fraction(value):
    raise ValueError(f"仅接受整数形式的 JSON 数值，收到 {value}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("file", nargs="?", type=Path, help="UTF-8 请求文件，缺省读标准输入")
    parser.add_argument("--batch-size", type=int, default=16, help="单批配置数，默认 16")
    args = parser.parse_args()
    sys.set_int_max_str_digits(0)
    try:
        data = args.file.read_bytes() if args.file else sys.stdin.buffer.read()
        request = json.loads(data.decode("utf-8-sig"), parse_float=reject_fraction,
                             parse_constant=reject_fraction)
        result = run(request, args.batch_size)
    except (ValueError, OSError, OverflowError, RecursionError) as exc:
        print(f"批量求解失败，{exc}", file=sys.stderr)
        return 1
    sys.stdout.buffer.write((json.dumps(result, ensure_ascii=False) + "\n").encode("utf-8"))
    return 0


if __name__ == "__main__":
    sys.exit(main())
