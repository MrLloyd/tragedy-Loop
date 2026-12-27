# 正向规则数学层 · 审阅入口

[OpenSpec 任务进度](../../openspec/changes/formalize-forward-rules/tasks.md) · [验收规格](../../openspec/changes/formalize-forward-rules/specs/forward-rule-semantics/spec.md) · [ADR-002](../architecture/decisions/002-math-layers.md)

本地数学交付稿。适用 FS、BTX、BTX+、MZ、MC、HSA、WM、AHR、LL 四人局。前八种的最终决战开关公开且整局固定，LL 用专属流程。单本特规、其他人数变体和运行时代码均在范围外。各文件的 B 行号指[流程正文](../../facts/text/articles/156717aa7f6b1574.txt)。

- [证据索引与裁定](coverage/index.md) · [配置条目](coverage/catalog.md) · [来源分工及 FAQ](coverage/sources.md)
- [类型、制作和参数](foundation/config.md) · [常量表](foundation/constants.md)
- [状态、历史、观察和替换证明](foundation/state.md)

ADR-002 对照表

|共享概念|正向使用|求解器可引用的含义|
|---|---|---|
|状态 s|推演续点|候选历史的末状态|
|行动 ℓ|带控制方的选择，另分自动和随机标签|历史边的输入，未必被看见|
|历史 g|初态和逐步转移|相容性约束的载体|
|观察 Oᵢ|席位投影|观察等价类的键|

未增加跨模块实现约束，未选择数据结构或技术栈。


## 推演和复核

1. 以 [F1–F2、F9](foundation/config.md) 锁定完整配置，取[常量表](foundation/constants.md)中的行号。
2. 用 [F3–F8](foundation/state.md) 及 [G1–G4、G10、G12](forward/algebra.md) 解释 [G5–G9、G11](forward/flow.md) 的每条边。按[角色](forward/cards.md)和[模组](forward/modules.md)查参数、触发和例外。
3. [整场输入](coverage/inputs.md)和[场景输入](coverage/questions.md)分别列出配置、选择与题设。独立复算时遮住定义中的 V 验算段、原文、以下结果及其他审阅材料，保留公式及常量。先记录合法域、所选标签、状态差分、各席消息与胜者，再按步骤比对。
4. [作者推导](coverage/traces.md) · [37 项规格场景](coverage/scenarios.md) · [交互、反例与验收](coverage/audit.md)。
5. [闭合与进展证明](coverage/closure.md) · [独立复算报告](coverage/comparison.md) · [第一组](coverage/blind-first.md) · [第二组](coverage/blind-second.md) · [场景组](coverage/blind-cases.md)。

## 验收结果

本次范围内数学文档验收通过。适用[决战开关与三项项目裁定](coverage/index.md)。[交互审计末节](coverage/audit.md)分列来源核查、全域证明、独立复算及 OpenSpec 格式结果。变更保留在活动目录，未归档。
