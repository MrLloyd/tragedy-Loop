# Proposal

## Why

[第六步](../implement-joint-rule-pruning/proposal.md)已支持逐历史搜索，但专门的提前槽位限制集中在 FS 的特定组合。[随机计时](../../../lean/audit/joint/random-latency.md)中 36 条有 15 条在 1 秒内命中、13 条在超过 1 秒至 5 秒内命中、8 条中止，尚未测定重复展开占比。

## What Changes

- 任何代码修改前，在 docs/inverse 对[原始解空间](../../../docs/inverse/solution-space.md)完成全域逐历史双向推导及独立审查。方案变动先重证。
- 从[逐键出处](../../../docs/inverse/rule-coverage.md)、只读 facts/、正向数学层和同版 Round.program 核对九模组全部规则，提前传播直接与间接必要条件，直到稳定。无排除依据时保留分支。
- 消除提示、结构展开、通用枚举、追加间可证明等价的重复工作，保留所有相容历史和续行。按原条件复测并定位慢查询。
- 启用另须 Lean 全称证明、调用前提和入口对应核验及独立复验。

## Capabilities

### New Capabilities

- `joint-inference-reuse` 在同一联合查询中提前推导规则约束并安全共享搜索工作。

### Modified Capabilities

无。当前无已归档规格，沿用第六步的查询契约。

## Impact

遵循[架构](../../../docs/architecture/README.md)第 02、05、09 节及 ADR-002、006、007、009、017、019。仅涉及主人公联合求解器数学层 docs/inverse、实现 lean/Protagonist、验收 lean/audit/joint。保持正向规则、授权、键投影和 open、more、append 协议，不增加求解器或回退入口，不改 UI、适配层和决策器，不承诺每条规则都能剪枝或每次查询都能在时限内命中。本次只提交规划。
