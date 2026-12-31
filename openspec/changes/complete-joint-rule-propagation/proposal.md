# Proposal

## Why

在 BTX 医院事故中，医生无保护却存活可以限制主线，同批主人公死亡却会掩盖关键人物的失败公告。当前联合求解器可以逐步核对这种历史，但[旧索引](../../../lean/audit/joint/rule-index.tsv)无法回答哪些限制已在生成完整制作或展开后续路径前实际生效。

## What Changes

- 以[原始解空间](../../../docs/inverse/solution-space.md)为基准，复查九配置第五层的数学完备性。对照[逐键目录](../../../docs/inverse/rule-coverage.md)、[事实来源](../../../facts/canonical/source-policy.md)、[正向定义](../../../docs/math/README.md)和同版 Round.program，补齐逐条适用域、例外、发布、依赖和证明。所有适用输入的双向等价证明及独立复审先于任何实现修改。
- 把制作、观察、行动、能力、事件、跨时关系接入唯一求解入口。在最早有足够证据时，按共享制作、各条历史及其分支分别传播，更新受影响的旧条件，保留其他可能和未查工作。
- 按条款核对规则、可执行关系、实际调用、收缩或保留原因、Lean 定理与独立反例。要求验证提前排除的效力和完整历史的保留，拒绝仅靠索引、重新推演、提示排序或单个配置通过验收。
- 保持变量约束与最终命中的区别。内部保留全部相容历史和续行，输出仍为已核实的候选片段。所有启用前提通过后，按原发布流程复验唯一程序。

## Capabilities

### New Capabilities

- `joint-rule-propagation` 覆盖第五层各条款在部分制作和历史中的双向推导、跨阶段反馈更新、可验证的提前排除和保留。

### Modified Capabilities

无已归档规格。承接[逐历史搜索](../implement-joint-rule-pruning/design.md)与[增量续算](../implement-joint-incremental-frontier/design.md)。本变更细化[去重任务 3.2](../deduplicate-joint-rule-search/tasks.md)中的传播部分，复用同一套成果，不另建实现，不代签该变更的去重及性能任务。

## Impact

按[架构第 02、05、09 节](../../../docs/architecture/README.md)和 ADR-002、006、007、009、017、019，仅涉及主人公联合求解器的数学层 `docs/inverse`、源码 `lean/Protagonist`、验收 `lean/audit/joint` 及对应文档。正向独占合法性、结算与发布。保持四席九配置、现有权限、输入协议、判同、终局边界和单一入口。无新规则、界面、决策、主持输入、回退入口或独立性能工程。
