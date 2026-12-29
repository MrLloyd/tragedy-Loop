# Proposal

**沿用初始解空间定义，以方案 B 保留完整历史，建立递归增量求解的数学证明**

交付入口为[全历史等价证明](../../../docs/inverse/joint-increment.md)、[九配置与截点](../../../docs/inverse/joint-increment-boundaries.md)、[决策前观察](../../../docs/inverse/joint-increment-decisions.md)和[独立审查](../../../docs/inverse/joint-increment-review.md)。[2026-12-28 交接记录](discussion-2026-12-28.md)保留为历史讨论。观察前提、临时查询和结论以本稿及上述数学文档为准。

## Why

[原始定义](../../../docs/inverse/solution-space.md)已经规定哪些剧本符合主人公的全部观察。一个剧本只要有一条合法历史就能入选，但今天同样能解释盘面的两条历史，明天可能只有其中一条还能继续，单凭今天的剧本名单无法判断是哪一条。

## What Changes

以游戏规则和正向数学定义为前提。主人公保留实际收到的同时结算告知，从者先看实际移动再决定跟随。两项均按本次指定的观察前提处理，不补造公告时刻。证明两边使用同一发布约定，工作止于第三层。

1. **原始解空间定义**。沿用 Sₐ(H) 及其游戏键投影 Qₐ(H)，保留初见前的先验与初见后的相容性定义。
2. **观察与求解边界**。固定受众，②整批暗置后、③首牌前独立被动求解，③逐次记录，④结束再求解。⑤⑨通常整段核对，⑥按结算或拒绝反馈核对，⑦将发生判定与发生后的效果分开，⑧随下一段核对。检查九配置、中断及选择前新增信息。
3. **递归增量求解证明**。方案 B 保留每个原写法的全部相容合法历史。证明单次延伸恰好覆盖有共同整步前缀的目标路径。采用方案一，决策前新增观察可能区分历史时临查，绝不据此替换可靠起点或永久排除。选择与反馈继续累积。每次正常查询从对此目标有保证的起点核对累计列，缺保证直接取原定义。对任意有限次穿插逐路径证明可靠、完备，再取剧本类和游戏键投影。

交付物为 `docs/inverse` 中的数学证明、适用边界清单与独立审查记录。通用剪枝定理、具体规则剪枝、算法优化均在范围外。

## Capabilities

### New Capabilities

- `joint-incremental-inference` 规定方案 B 的完整历史、递推条件与逐路径等价验收。沿用[前稿](../refactor-joint-incremental-proof/proposal.md)的能力名，仅本变更交付本轮证明，两稿不重复实施或同步。

### Modified Capabilities

## Impact

依据 [arc42 第 02、05、09 节](../../../docs/architecture/README.md)及 ADR-002、006、007、009、017，仅在主人公联合求解器数学层交付证明与独立审查。依据[规则正文](../../../facts/text/articles/156717aa7f6b1574.txt)、[正向流程](../../../docs/math/forward/flow.md)、[同时结算](../../../docs/math/forward/algebra.md)和[逐席观察](../../../docs/inverse/observation-solver.md)。保留[既有证明](../../../docs/inverse/joint-proof.md)和原定义，不修改规则、事实库、代码、接口、UI 或决策器，不启用优化。未证同边尾项及未确定的发布时间不作为递推保证，不据此宣称任何实现已符合新增观察前提。

审阅时可先看[证明设计](design.md)的初始对应和递推条件，再核对[验收场景](specs/joint-incremental-inference/spec.md)与[任务清单](tasks.md)。
