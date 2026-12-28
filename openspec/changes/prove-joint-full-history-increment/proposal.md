# Proposal

**沿用初始解空间定义，以方案 B 保留完整历史，建立递归增量求解的数学证明**

继续讨论请先读 [2026-12-28 交接记录](discussion-2026-12-28.md)。⑥、⑦的求解时点和从者的观察顺序有新讨论，尚待同步到设计和验收场景。

## Why

[原始定义](../../../docs/inverse/solution-space.md)已经规定哪些剧本符合主人公的全部观察。一个剧本只要有一条合法历史就能入选，但今天同样能解释盘面的两条历史，明天可能只有其中一条还能继续，单凭今天的剧本名单无法判断是哪一条。

## What Changes

以正式正向游戏数学模型为已知前提。证明工作止于第三层。

1. **原始解空间定义**。沿用 Sₐ(H) 及其游戏键投影 Qₐ(H)，保留初见前的先验与初见后的相容性定义。
2. **观察与求解边界**。固定受众，明确逐席记录、整批发布、阶段更新、中途查询和中断出口。区分允许查询的时点与可以直接递推的时点。
3. **递归增量求解证明**。采用方案 B，保留每个剧本截至当前的全部相容合法历史。证明初始对应、单次延伸的充要条件，以及任意有限次更新后与从头求解逐路径相等，再推出原剧本集合和游戏键集合相等。

交付物为 `docs/inverse` 中的数学证明、适用边界清单与独立审查记录。通用剪枝定理、具体规则剪枝、算法优化均在范围外。

## Capabilities

### New Capabilities

- `joint-incremental-inference`：规定方案 B 的完整历史、递推条件与逐路径等价验收。沿用[前稿](../refactor-joint-incremental-proof/proposal.md)的能力名，本稿作为替代审阅稿，两稿不重复实施或同步。

### Modified Capabilities

## Impact

依据 [arc42 第 02、05、09 节](../../../docs/architecture/README.md)及 ADR-002、006、007、009、017，仅在主人公联合求解器数学层规划证明与独立审查。依据[正向流程](../../../docs/math/forward/flow.md)、[同时结算](../../../docs/math/forward/algebra.md)和[逐席观察](../../../docs/inverse/observation-solver.md)。保留[既有证明](../../../docs/inverse/joint-proof.md)和原定义，不修改规则、事实库、代码、接口、UI 或决策器，不启用优化。

审阅时可先看[证明设计](design.md)的初始对应和递推条件，再核对[验收场景](specs/joint-incremental-inference/spec.md)与[任务清单](tasks.md)。
