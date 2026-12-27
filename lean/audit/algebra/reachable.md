# 非终局进展与自动下降

2026-12-26 16:34:28 当前静态装配通过，16:34:57 `lake build Rules.Reachability` 成功。16:37:04 `lake env lean audit/algebra/Progress.lean` 的 [独立类型与传递公理检查](progress-380666f21e.txt) 通过。候选 380666f21e 的 [21 局](paths-380666f21e.json) 及 [19 路独立复算](independent-380666f21e.json) 均通过。以下模块链接均指向本次正式规则包的源码。

[量化](../../Rules/Reachability.lean) 以任意 JSON、Flow.beginGame 成功的任意首态和所有原始 Machine.Reach 前缀为域。[开局双向](../../Rules/Installed.lean) 保证恰覆盖制作解码及合法条件。没有将可达限制为有效选择、测试数据、已知玩法或有限天数上界。Rule.reachable_progress 的结论为原始单步存在；Rule.reachable_modes 另证原始枚举成功非空、每个标签当且仅当存在真实后继，以及有效枚举为非空有序子列并有相应的双向结论。Rule.reachable_effective 由此消去枚举见证。Rule.reachable_descent 对所有合法自动标签下降。Rule.shrinking_questions 对判定返回答题严格减少余题。[检查文件](Progress.lean) 独立写出开局、可达和结论类型，若缩窄量化或增加未消去假设将不再通过。

|失败位置|排除依据|
|---|---|
|表达读取、类型、折叠源、悬空调用、未绑定、布尔守卫|[实装检查](../../Rules/Certified.lean) 覆盖各根、时点、节点及写权限。initial_full 与 reach_complete 保证每步读视图及历史完整，SafetyEval 与 checked_eval 证明实际求值成功|
|调用未返回、同步收集未完成、无节点或多节点|[真实图](../../Rules/FinaleRound.lean) 从首帧沿全部实际出口保持 Plain。图覆盖核验每个目的地。[分类](../../Rules/ProgressPack.lean) 与 [合并](../../Rules/Progress.lean) 在 203 个地址证明活动守卫单一；第六个七续由段成本上界证明不可达|
|空决定者、非终局空域、域形状、输入值绑定|实装各入口的正性及 [域与输入](../../Space/SafetyProgress.lean) 的 generated、TotalChoices 证明元素存在与可绑定。分别见[放置与移动](space-deal.md)、[来源与事件](events-sources.md)、[决战](invariant.md) 和 [友好](../../Rules/FriendlyReviewTotal.lean)。资格锁定由 Progress.eligible_reach 推出|
|写入、重名、错权限、出口不唯一、空赢家、消息类型|execute_total 覆盖预写、提交、选出口、transfer 和发布，step_progress 对每个生成标签给真实执行结果。反向由成功的 step 拆到域成员，详见 [SafetyExact](../../Space/SafetyExact.lean)|
|终局无边和非法标签|这两个是有意的拒绝。非终局进展包含所有真实域成员；终局不应用该命题。非法输入没有后继，不算无选项或自动跳步|

方案未把类型安全等同于牌区、位置、资源等值不变量。7.1 另验，原始进展本身也不推出 7.9 的整场有限终止。此次先在新命名空间核验，旧版未切换。

