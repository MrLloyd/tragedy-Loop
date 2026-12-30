## Why

[第三层递推证明](../../../docs/inverse/joint-increment.md)已给出从完整旧历史继续的条件。[当前追加](../../../docs/inverse/joint-history-search.md)只优先延伸旧命中，仍从初见重建全域，结果一致也会重复搜索已完成的历史。

## What Changes

- 在唯一联合求解器落实方案 B。每个正常查询保留全部相容历史及未决工作的无损表示，覆盖九配置的单席与明示三席授权。
- 逐项落实[边界表第 5 节](../../../docs/inverse/joint-increment-boundaries.md)。具备已证递推条件时必须沿用旧进度，禁止重启全域、重放已完成前缀。条件不成立时按表选更早可靠起点。
- 分开验收逐历史双向等价和实际执行零重复搜索。增加“结果相同但偷偷从头重算”的负测。正式求解不设时间上限，仅测试可截止。

## Capabilities

### New Capabilities

- `joint-incremental-frontier` 规定可续算状态、追加调度、临查隔离及实际重搜检查。

### Modified Capabilities

无。沿用现有查询协议，关联[第六步实施](../implement-joint-rule-pruning/design.md)与[同计划去重](../deduplicate-joint-rule-search/design.md)。

## Impact

依据[架构 02、05、09](../../../docs/architecture/README.md)及 ADR-002、006、007、017、019。补充证明在 docs/inverse，程序在 lean/Protagonist，验收在 lean/audit/joint。保持正向合法性、发布时序、授权和游戏键投影。规则依据沿用[原始定义](../../../docs/inverse/solution-space.md)及边界表来源。不修改 facts、正向、决策器、适配或 UI，不新增求解器或入口。
