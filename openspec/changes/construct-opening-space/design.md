# Design
## Context
沿用 ADR-010/011 与[原定义](../../../docs/inverse/solution-space.md)。文字忽略是明示规则。原始历史匹配与可复核基线保留。
## Goals / Non-Goals
**Goals:** 授权观察为唯一游戏输入。用有限制作结构和自然数参数表示首盘。分页不中断候选域。
**Non-Goals:** 不以授牌以后的盘面代替首盘，不自动猜测仙人限度，不改变正向存档。
## Decisions
[ADR-012](../../../docs/architecture/decisions/012-opening-space.md) 对比文本遍历和制作约束构造。读取正式目录，分配身份槽和秘密日历，复用制作谓词和整步正向观察。区分原键、游戏键、带自然数变量的首盘族。保留原始全域作为独立核验依据。
## Risks / Trade-offs
枚举随人数增长，分页只报告已核片段。用独立反例审查和全称证明核验规范表示及可执行分支。
