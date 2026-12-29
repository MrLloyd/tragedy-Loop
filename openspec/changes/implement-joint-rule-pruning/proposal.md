# Proposal

## Why

现有主人公联合求解器能找到相容键，但首个命中不足以支撑逐历史续算。第六步要让第五层已证明的直接与间接剪枝进入同一 Lean 执行链，并确保每条合法历史都能继续搜索。

## What Changes

- 先证明具体表示、调度和规则检查在全部适用输入上与[原定义](../../../docs/inverse/solution-space.md)双向等价，独立审查通过后再编码。
- 在现有 open、append、more 内维护可续算的历史前沿，按授权反馈定位查询边界，传播共享约束并执行有证明的剪枝。
- 以[第五层证明](../../../docs/inverse/joint-rule-pruning.md)及[覆盖表](../../../docs/inverse/rule-coverage.md)追踪规则出处和实际调用，核对只读 facts/ 与正向程序。对无排除力的反馈保留全部相容续行。
- 完成 Lean 全称定理、实际入口核对、独立反例审查和性能测量后才允许启用。

## Capabilities

### New Capabilities

- `joint-history-search` 在既有主人公联合求解器中按完整历史增量搜索、剪枝和投影。

### Modified Capabilities

无。前五层数学定义保持有效。

## Impact

依据[架构](../../../docs/architecture/README.md)第 02、05、09 节及 ADR-002、006、007、009、017、019。数学衔接归 docs/inverse，求解器实现归 lean/Protagonist，验收归 lean/audit/joint。沿用正向语义、权限和键输出，不修改游戏规则、UI 或主持数据接口，不增设求解器、回退入口或自定义规则集，不承诺最强剪枝。本提案阶段不改代码。
