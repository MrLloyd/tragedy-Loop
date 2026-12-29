# Proposal

**主人公联合求解器第四层 · 通用剪枝定理**

## Why

同一剧本的两条历史可以有完全相同的观察，却消耗了不同的限次。只核对剪枝前后的剧本名单会漏掉这种误删，下一次查询可能失去唯一合法解释。

## What Changes

- 固定当前完整授权观察 K，定义一个部分制作或历史分支的全部合法补全。给出在展开所有补全之前就能证明分支无解的充分条件。
- 建立观察相容性、变量域、关系支持、数量与容量、来源与可达性、分支覆盖与冲突组合六组定理。明确每次可排除的对象、依据和期限。
- 沿用[方案 B](../../../docs/inverse/joint-increment.md)，证明任意有限次合规剪枝后，每次查询仍保留全部且仅有的相容原写法与路径，再还原剧本类和游戏键。沿用[正常时点与切点](../../../docs/inverse/joint-increment-boundaries.md)，临查不永久删枝。
- 给第五层列出实例化时需证明的前提，用已有案例和独立反例审查检验边界。具体规则推导及第六层算法优化留待后续。

## Capabilities

### New Capabilities

- `joint-pruning` 规定联合查询中允许排除哪些分支，以及怎样验证剪枝保持全部相容历史。

### Modified Capabilities

无。

## Impact

依据 [arc42 第 02、05、09 节](../../../docs/architecture/README.md)及 ADR-002、006、007、009、[017](../../../docs/architecture/decisions/017-joint-protagonist-solving.md)、[019](../../../docs/architecture/decisions/019-choice-order.md)。仅涉及主人公联合求解器数学层。实施交付在 `docs/inverse` 内的定理、适用条件、独立审查与索引。

以[原始解空间](../../../docs/inverse/solution-space.md)、[制作](../../../docs/math/foundation/config.md)、[状态与观察](../../../docs/math/foundation/state.md)、[原始结算](../../../docs/math/forward/algebra.md)与[流程](../../../docs/math/forward/flow.md)为依据。不改变游戏规则、权限、判同、时点或现有入口。不改事实库、Lean、协议、UI、决策器及发布清单，不构建、不启用优化。

[设计](design.md) · [验收场景](specs/joint-pruning/spec.md) · [任务](tasks.md)
