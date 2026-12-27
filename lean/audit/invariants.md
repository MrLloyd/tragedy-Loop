# F8 状态和可达性核对

[基线](../../docs/math/foundation/state.md)与 [Inv](../Model/State.lean) 分开审阅。Reach 只取合法制作的初态和实际成功单步的闭包，未把待证性质写成可达前提。[验收命题](Acceptance.lean)仍缺 reachable_inv、reachable_progress、reachable_descent。

|分量|实际定义|已检查的范围|
|---|---|---|
|制作、初态与历史|Config.Valid、initial、Reach、appendEdge|[State](../Proof/State.lean) 的 initial_safe、initial_unique 覆盖当前 Inv 初态。[Transition](../Proof/Transition.lean) 的 reachable_history、reach_replay_iff 证明制作保持和日志一致|
|轮日、位置、实物和牌|Inv、Board.safe、Board.keys|[Preserve](../Proof/Preserve.lean) 的 commit_preserves_board 以原盘安全和提交成功为前提，覆盖结算本体。移动、写入、发牌、跨轮等还需接入保持证明|
|字母、资格、胜者|LetterOrder、Core.control、outcome|[Winners](../Proof/Winners.lean) 的 eligible_nonempty、branch_winner、lock_nonempty、prepare_winner、judge_winner 处理资格和胜者。[Loop](../Proof/Loop.lean) 的 loop_exit_preserves 处理轮次边界、快照和字母|
|来源与时间|Core.references、Program.inBounds、Frozen.inBounds、Frame.inBounds|[References](../Proof/References.lean) 的 reachable_entry、append_references、fresh_batch、executed_fresh 检查日志前缀、来源编号及提交前的盘。全部分派对这些约束的保持尚未完成|
|控制栈与非终局进展|Core.control、instruction、step|非轮内使用 Cursor 自身作为根帧，active 使用类型化续栈，finish 无后继。[Progress](../Proof/Progress.lean) 的 generated_progress 需要先证明指令生成成功。[Descent](../Proof/Descent.lean) 的 outside_progress 覆盖非轮内游标，答题还要证明有剩余题目|
|自动推进|autoRank、expand|[Commit](../Proof/Commit.lean) 的 due_descent 约束日末前置之后的到期分支，executed_kill_requires_request 约束死亡后续。outside_descent 覆盖所有非轮内自动边，续帧有局部下降证明。仍需证明整条轮内分派的下降|

在 lean 目录运行 `lake env lean --run tests/Invariants.lean`。读取 isolated.json 的制作与非自动标签，直接用 Lean 解释执行，检查 21 份初态和 2065 步的盘、键、控制、来源、轮日和胜者。该测试没有穷举合法输入。

使用 `lake env lean --run tests/Invariants.lean alternatives`，从这 21 局的每个非自动输入点另选一次。枚举普通菜单、抽取和这批制作中的幂运算域，放置只取首页首项、中间项和末项，排除原选择。每次改选都通过 expand 走至下一个输入点或终局，对新增的每一条边检查上述分量。共 2842 次改选，另查 7584 步。按路径计数，可能多次经过同一状态。没有递归展开第二个改选。

## 为什么不能仅靠 Inv 归纳

在 lean 目录执行 `lake env lean audit/Induction.lean`。[归纳反例](Induction.lean) 对任意合法制作给出两个满足当前 Inv 但不可达的状态。两者首个日志标签都是自动，而初态必须选择队长。synthetic_unreachable 使用 reach_replay_iff 排除可达性。

- inv_not_progress 将空手牌与放置指令配对。盘面约束和引用约束都满足，非终局却无边。
- inv_not_inductive 只留下步骤尾，既无结束要求也无下一条指令。单步成功后仍为轮内游标，续栈却已为空，违反控制分量。

因此仅以 Inv 为归纳假设的全域保持与进展命题都为假。原验收命题量化 Reach，未被反例否定。证明应在同一次可达归纳里维护更强的辅助性质，包括发牌后各席保有的可循环手牌下界、阶段与剩余指令的合法组合、冻结批来自哪些构造及其资源约束。须从构造与实际边推导这些性质，不能把它们作为新增的可达前提。

## 进展证明的边界

[Program](../Model/Frames.lean) 将动作、阶段、事件、友好、结束与完成后续分开。轮内执行器穷举指令构造子。事件计划至少有一个段，前缀长度为自然数。Job 仍用于记录、写入和延迟任务的载荷，死亡参数仍需校验。Live 排除轮内直接生成终局，选择构造子要求非空域。

[Domain](../Proof/Domain.lean) 证明任意状态的成功空枚举当且仅当有胜者。对尚无胜者的状态，无合法边当且仅当 instruction 报错。此处没有把执行成功作为假设。

[Incidents](../Proof/Incidents.lean) 覆盖全部 EventOp。先从 Config.Valid 恢复真实日历行及侦探候选非空性。联合参数按每段给出一个存在性见证。四块版图去掉两个来源各自所在区域后仍有共同目的地。自移、可疑信件和孤守都能取该地，其他段没有移动请求。按来源取积后至少保留一组相容参数。正式程序仍枚举全部相容选择。

[Submission](../Proof/Submission.lean) 直接对 step 证明 submit_progress_iff。任意轮内提交有边，恰好等价于批号未用、冻结盘一致、同卡移动目的地相容、balances 能返回资源结果。若已知当前 references，前两项自动满足。movement_domain 同时证明从者跟随不会让相容移动的域变空。continuation_progress 覆盖 tail、resumeAt、completed 三类续帧。continuation_descent 证明这些帧按实际单步推进时自动秩下降，排除 completed 内联执行单个完成触发的情况，该情况还需约束相应触发体。

全域进展还要排除其他栈顶的报错，例如空栈、放置域或友好参数为空、过期提交、转移和护卫资源冲突、答题游标无题。事件之后进入提交或死亡后续时，已离开 EventOp 的量化范围。保持与降秩也需沿实际边证明，不能从可达集删去失败状态，或以自动补步的运行时拒绝代替证明。
