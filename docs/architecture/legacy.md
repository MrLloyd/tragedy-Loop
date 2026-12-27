# 旧正向引擎的保留范围与回退

## 当前入口

[ADR-007](decisions/007-rule-algebra.md)把独立正向推演切换到 [AlgebraMain.lean](../../lean/AlgebraMain.lean)。[Lake 清单](../../lean/lakefile.toml)中的 `forward` 和 `algebra` 都以此为根，调用 `Rule.Driver.serve`，装入 `Round.program`、`Round.extra` 与 `Round.policy`。正式规则和证明使用 `Rules`、`Calculus`、`Finite`、`Space` 及 `CertifiedRules`。这四个库没有导入旧 `Model`、`Adapter` 或 `Proof`。规则以[现行数学稿](../math/README.md)为准，差异按[验收记录](../../lean/audit/algebra/release.md)追溯至事实、裁定和表达。

## 隔离复验

旧 Python 规则包的 18 个文件与[受审冻结包](../../lean/audit/algebra/baseline/locked.zip)逐字节一致，已移除根目录副本。21 个旧测试独立保存在[回归包](../../legacy/regression.zip)。原 Pyodide Worker、旧 UI 包及专用依赖已清除。保留 verification 以满足严格验收的来源核对，旧 Lean 候选仅用于历史对照。

从根目录运行以下命令。[隔离脚本](../../legacy/verify.py)核对冻结摘要，把所需文件解到一次性目录，子进程结束后自动清理。旧 API 不再作为工作区可导入模块，旧文档中的命令针对原版本。

```powershell
python -B -X utf8 legacy/verify.py tests
python -B -X utf8 legacy/verify.py structure
python -B -X utf8 legacy/verify.py independent 0
```

independent 后不加编号可跑全部对照，其他可选项包括 branches、replay、scenarios、benchmark。当前程序出现差异时保留制作、最短输入前缀和正式摘要，按[正式验收说明](../../lean/README.md)复核，禁止在同一局内切换实现。

旧诊断脚本 events_prefix、events_q3、branch_diff 把名为 forward.exe 的程序当作旧候选，历史复跑须在隔离目录放置已核对的 88165639 原程序，不能对当前工作区直接使用这些脚本作异版比较。
