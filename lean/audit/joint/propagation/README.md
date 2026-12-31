# 第五层本次联合验收

新版入口与证明见[第四层对接及第五层分项复核](Connection.md)。历史批次的记录保留各自版本号。未启用发布。

依据[编码核签](../../../../docs/inverse/propagation-signoff.md)和[源码基线](../../../../docs/inverse/propagation-baseline.md)。从仓库根在 PowerShell 执行。

## 改动前的空目录实测

```powershell
python -B -X utf8 lean/audit/joint/propagation/baseline.py
```

[脚本](baseline.py)按当前工作树核对正向清单，复制同一份联合入口与依赖至空临时目录。构建后按[原请求](../example.jsonl)逐条喂给同一进程，复用[原采样器](../history_cost.py)。只向标准输出打印新记录，退出后删除临时目录。重测改动前结果需要[记录](baseline.json)内逐项摘要一致的输入，联合摘要 a84b2a95cffa2752a4dc0221e6b4c768844b584d93df73d260b9f928b8f11237。编译器取仓库 .tools 下恢复的 Lean 4.19.0，无借用其他工程的库或二进制。

2026-12-30 实测依赖 109 个模块，三批依次 1、1、0 键，峰值 43520000 字节。另有并行编译，逐次耗时仅为这次环境下的基线观测，不能单独证明性能提升或满足发布时限。与旧[逐批记录](../history-after.json)的差异保留。未覆盖原发布、候选、历史文件或旧构建。

## 有限层扫描与联立

```powershell
$env:Path = (Resolve-Path .tools/lean-4.19.0-windows/bin).Path + ';' + $env:Path
Set-Location lean
lake -f protagonist.toml build Protagonist.FactorJoin
lake -f protagonist.toml env lean --run audit/joint/propagation/FactorCheck.lean
```

[实测入口](FactorCheck.lean)的 13 组断言全部通过。调用 [Factor](../../../Protagonist/Factor.lean) grid → Family.seq 逐轴商余 → plan 以 Nat 原位驱动 [BuildScan](../../../Protagonist/Propagation.lean) → Network.run → propagate → pump → RowScan，按严格缩短后的实际变量表重新入队。单表 shape、row_iff、scope_ok、unique 给出实际每行全轴恰一次、读集和初域条件。Network.stable 与 survives 分别核对终态和真实共同赋值。strengthen_safe 要求新变量与全部既有作用域分离，扩行则从原域重算。

实测 33 轴、末端单值产生 33 次收缩，闭环有无证据分别检验。每个扫描阶段都比较切分与整次结果。二值三角形逐表零删除，[seek](../../../Protagonist/FactorJoin.lean) 联立无见证。同一链首尾异值冲突，同值保留并返回原行下标。另验增表、哨兵、空轴、换版、未知及末行支持。support_iff 将实际修订后查得行束的存在性双向归约到初域上的同一单值见证，不要求只在满足逐表稳定时已有共同赋值。六个传递公理清单仅含 propext、Quot.sound 或 Classical.choice。调用证据限于本项，实际游戏分支另验。
