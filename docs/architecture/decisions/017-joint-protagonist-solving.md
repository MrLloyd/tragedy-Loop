# ADR-017 用同一组制作变量连接各时点的合法解释

2026-12-27 提出，2026-12-28 已采纳并实施。关联 [build-joint-protagonist-solver](../../../openspec/changes/build-joint-protagonist-solver/proposal.md)。

## 背景与约束

一个剧本可以有不同的幕后行动，稍后的信息足以推翻其中一条路径。需要在第一份完整剧本产生之前利用新观察，同时保留 原始解空间的存在性语义和逐席权限。

## 备选方案与取舍

逐份制作展开所有路径会重复处理确定信息。按角色独立保留候选会丢失身份容量、来源和限次之间的关联。采用带分支条件的联合约束，增加维护状态和证明成本，以换取早期排除和跨时间传播。

## 决定与理由

新 Lean 求解器共享制作变量，按时间分别保存当前身份、资源、观察位置和控制条件。普通身份用带容量匹配，能力来源和事件条件作为可双向检查的关系。必要条件可用于排除，命中必须能还原同一条正式路径。正向规则独占合法性和发布语义，界面与运行适配不参与推理。


## 影响及验证方式

[设计](../../../openspec/changes/build-joint-protagonist-solver/design.md)规定四项证明及独立对照。[数学证明与交叉审查](../../inverse/joint-review.md)先于实现。[实际入口验收](../../../lean/audit/joint/verification.md)分列 Lean 全称命题及调用点的数学前提。[独立对照](../../../lean/audit/joint/validation.md)记录工作量、耗时与峰值内存。

当前仅发布 [protagonist.exe](../../../lean/Protagonist/README.md)。支持从正常首盘至决战入口或直接终局的观察。重开只交授权记录。故障时停用[发布清单](../../../lean/audit/joint/release.json)中的唯一入口。
