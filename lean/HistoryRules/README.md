# 主人公后续历史求解

这是[全历史求解器](../Inverse/README.md)的独立本地入口。对九配置使用同一套正式规则表达和各自的原始合法域。单次查询返回当前枚举阶段已经找到的剧本键。即使返回空列表，也不能据此判定全局无解。

## 构建与调用

从仓库根目录用 PowerShell 执行。构建仅向本机 `.tools/history-rules` 同步指定依赖和输出，不调用主目录的 Lake。

```powershell
python -B -X utf8 lean/HistoryRules/build.py
.\.tools\history-rules\.lake\build\bin\historyRules.exe
```

进程逐行读写 UTF-8 JSON。一个进程保留一个会话。字段说明如下。

|输入|含义|
|---|---|
|`op`|独立查询 `solve` 保留旧会话。成功的 `begin` 建立或替换会话。`advance` 在本进程内续算。|
|`audience`|字符串 `"0"`、`"1"`、`"2"`，或明确获准联合查询的 `"team"`。续算保持不变。|
|`history`|该席 observe 返回的完整对象，含 initial 和有序 messages。联合时按 0、1、2 提交三份。续算沿用已规范化的初见、已知消息，可追加。|
|`stage`|非负整数枚举阶段，续算时不减。阶段预算按原始成功边计，静默边也占用额度。不能按消息条数推断实际步数。|
|`starts`|可选的完整配置 **JSON 字符串** 数组，表示用户想先试的假设。提供时仍保留原始枚举。不传或空数组时仅枚举，低阶段可能没有合法根。续算禁止重设。|

成功返回 `complete=false`、`keys`、每键一份 `configs` 及 `stats`。代表配置只说明本次命中。错误返回 `error` 且原会话不变。更换受众、改写早期消息或降低预算请用 `begin`。退出进程后可用同一批假设和完整历史重新计算。

- `sharedHit` 和 `sharedMiss` 分别数本次复用的肯定与否定窗口。`expressions` 合计主写和发布差分表达式的复用。
- `guided` 数整条优先试探的命中。`expanded` 数实际汇总的内部节点和末步批。`excluded` 数末步已由完整发布排除而省去出口检查的标签。两步能力的优先顺序单独处理，未计入 guided。这些计数不能推算对局步数。

## 复现一个 FS 查询

以下示例可独立运行。依赖原仓库已构建的 `forward.exe` 来产生测试历史。标签只用于正向造样，求解时传入一份候选假设和授权历史。示例用已知正向路径长度选择一个可达到的预算。

```powershell
@'
import json, sys
sys.path.insert(0, "lean/HistoryRules/tests")
from common import session, view, keys
from fixtures import cases
x = cases()[1]
with session("forward") as f, session("historyRules") as solve:
    h = view(f, x, "0")
    args = dict(audience="0", history=h, stage=len(x["labels"]))
    r = solve("begin", starts=[json.dumps(x["config"])], **args)
    print(len(keys(r)), r["complete"], r["stats"])
    args["stage"] += 1
    assert keys(solve("advance", **args)) == keys(r)
'@ | python -B -X utf8 -
```

本例第一行应有一个命中且 `complete` 为假。实战中请仅使用自己有权读取的历史，按可用时间逐步增加预算。不要把真实隐藏配置或重放日志当作输入。测试专用 `historyBench.exe` 能从指定前缀截取局部窗口，不对外提供查询服务。

## 复核

```powershell
python -B -X utf8 lean/HistoryRules/tests/audit.py
python -B -X utf8 lean/HistoryRules/tests/fixtures.py
python -B -X utf8 lean/HistoryRules/tests/regression.py
python -B -X utf8 lean/HistoryRules/tests/performance.py
python -B -X utf8 lean/HistoryRules/tests/diverse.py
```

先运行构建，审查会核对当前源码与隔离镜像、受审正向基线及本次 Check 的传递公理。回归对照另需既有 `solver.exe`。性能脚本默认写标准输出。原始求值在深层高分支未命中时仍可能耗尽时间或内存。已保留原求解程序和分席界面，两个入口不共用运行中的会话。

详见[变更决策](../../docs/architecture/decisions/014-history-rules.md)、[逐配置核对](../../docs/inverse/history-rules/modules.md)、[原始定义与证明](../../docs/inverse/history-rules/proof.md)、[验收记录](../../docs/inverse/history-rules/verification.md)和[歧义台账](../../docs/inverse/history-rules/ambiguities.md)。
