# Proposal

## Why

主人公增量求解对每个剧本逐支展开到预算边界。即使一批后续行动只读取相同输入，或同一阶段、目标、来源与次数条件已排除给定观察，仍会重复推演。

## What Changes

- 为 FS、BTX、BTX+、MZ、MC、HSA、WM、AHR、LL 增加独立本地全历史求解入口。按正式规则封闭读集共享确定计算，按同一路径上联合观察的有界可达性排除重复搜索，保留未来全部查询。
- 依据 facts/ 的来源约定、F1–F5、G2–G12、逐模组条款及 Round.program。以原始 Solution 为准，分别核对数学、机证、入口、反例和分模组实测。
- 不变更事实、正向规则、判同、首盘、原有程序、UI 或决策器。不对无穷域宣告穷尽。

## Capabilities

### New Capabilities
- `history-rule-search` 提供可续的逐模组规则求解和授权观察核验。

### Modified Capabilities

无。

## Impact

新增独立 Lean 命名空间、构建与命令行、审查记录和 ADR。无网络和运行时外部规则依赖。
