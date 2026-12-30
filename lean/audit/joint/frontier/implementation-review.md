# 第三层主实现独立复审

复核范围为[提案设计](../../../../openspec/changes/implement-joint-incremental-frontier/design.md)和[核签后的具体表示](../../../../docs/inverse/joint-frontier.md)在主调用链中的落实。审查人未参与下述主实现的编写。本人参与了整步判定及其矩阵，本文只审查主链如何调用判定，不把[矩阵自测](cuts.md)再次计作独立验证。

**结论**　在同一进程、同一授权、正式模型固定、正常提交且持续给固定目标工作额度的条件下，未找到丢失相容历史或再次计算已完成根、正规形、原始边的反例。以下结论为源码和证明衔接复核，不能单独授权发布。仍须分别通过独立构建、传递公理、逐历史差分、实参轨迹及破坏性负测。

## 从入口反查可达状态

1. [Main](../../../Protagonist/Main.lean) 只调用 [Protocol](../../../Protagonist/Protocol.lean) 的 `serve`。每行从上一次提交的 `Memory` 进入 `request → handle`。追加先检查当前版本，再由 [Input](../../../Protagonist/Input.lean) 核对授权、初见、消息和选择组。三席要求显式席号及授权。各列的组序列等长且对应同一组矩阵，逐列做前缀检查会保留其他席有选择时本席的零，不能用新矩阵重分旧组。
2. `installGrant` 会生成空表。核对调用处，它仅作用于刚生成的 `start` 或 `blocked`，随后才由旧会话调用 `resume`。正常追加把原串表、全部树、旧票的求值结果、旧游标与正常目标栈接回新计划。[Initialization](../../../Protagonist/Initialization.lean) 的 `stable` 只用初见与席序，故连解析失败和初见不符也可继承。新请求的计划、授权、已发键和本版票据均重新建立。单靠 `owner_eq` 不能鉴别两局。局间隔离还依靠 `open` 不走 `resume`，且表只从该进程当前会话取得。
3. `auto` 仅记录时只更新 `recorded`，后续追加还要满足此记录。`more` 查当前正常版本。`temporary` 在临时分支上执行，返回旧内存。解析拒绝、失效版本、越权、改写旧列和执行失败均不提交工作。已有全域冲突沿用原规则的独立反证，`Covered.ready` 只讨论正常可查版本。不能从零命中、无新键或外部中止推出冲突。
4. [Schedule](../../../Protagonist/Schedule.lean) 的实际分派为 `run → advance → one → pick → visit → Init.fetch → Frontier.runPump → finish → accept`。空地址只做空接收。旧的 `page`、`universal`、`examine`、`suggest` 和 `continueAt` 未被这条运行路径用来补搜。证明里出现它们时要与运行调用区分。

## 对完整性尝试构造反例

|试图丢失的见证|代码中的挡点与证明范围|
|---|---|
|同一游戏键、同盘面、轮内使用状态不同的第二条历史|[Frontier](../../../Protagonist/Frontier.lean) 按原串保存含完整日志的状态。优先队列去重的是原串，领取后处理整棵树，未按游戏键选一条历史。`finish` 同时核验已结清与未决节点。输出去重发生在 `additions`。|
|快速列表为空、旧版刚好命中、已超旧列尾或有尚未访问的兄弟|不合前缀的叶保留，命中只暂停快速轮。部分叶携带正规形和已处理标签。完整轮取 `restRows`，仍可从已命中节点延伸静默尾。[FrontierProof](../../../Protagonist/FrontierProof.lean) 的 `gap` 保证任意真实边的子节点已在树中或父叶仍有余域，`wave_good` 和 `pump_good` 保持该条件。`Good.partition` 给出可达与已生成或未决的双向等价。`Good.complete` 对任一深度内真实见证给出完整轮后的成员关系。|
|同边同时发两条消息，或三席各有旧切点却不能同时切开|[Observation](../../../Protagonist/Observation.lean) 的 `exactView` 核对同一日志上的全部授权列及组列。`resumeOrder` 在旧命中之后优先选已有切点的未决串，其余仍入队。`accept` 为每条新命中保存对应版本与位置或无旧切点的结果。判定在此用于排序和归属。执行从各支已保存的进度继续，未把路径倒退到切点，也未以一个分支的切点过滤其他分支。|
|空批后两次追加，唯一见证的旧地址已经过去|[Equivalence](../../../Protagonist/Equivalence.lean) 的 `late_iff` 从任一原串的生成地址选足够大的深度，用两次对角编址得到任意晚的完整页。[Fairness](../../../Protagonist/Fairness.lean) 的 `append_covered` 只继承 `Stored`，从旧游标设定新 `since`，不假定旧页已按新目标核验。`visit_ok` 用 `Good.complete` 证明实际完整页包含该页基准的所有命中。`advance_ok` 证明优先项耗尽后继续推进。`advance_add`、`eventual_hit` 共同覆盖固定版本任意正额度分批。|
|每个键都对，但丢了一条同键原始路径|[Projection](../../../Protagonist/Projection.lean) 的 `restore_path` 从初始空日志和每步追加事件还原标签串。`per_history` 固定原串和标签串建立双向等价。`report_iff` 另证实际回复只含相对本版本已发集合的新增有效键，且批内无重复。两项分开检查。|

## 反查重算和伪证

- [FrontierRun](../../../Protagonist/FrontierRun.lean) 的 `runLeaf` 只为首次展开的叶请求正规化。部分叶在快轮不动，完整轮只请求差集，已结清节点不进入 `runSweep`。`idle` 早停由 `stopped` 证明等于继续规定轮数。逐边实际值来自 [StepTraversal](../../../Protagonist/StepTraversal.lean) 的 `ask` 和 [StepReuse](../../../Protagonist/StepReuse.lean) 的 `request`。散列只分桶，判等还包含原串、整个状态、执行所用正规形及标签。给定原串与完整标签串，确定性固定状态和正规形。反过来日志还原标签串，故这些键不会把一次工作分成两个跨版身份。
- 单独假设 `Good` 不够证明节点唯一。例如把种子叶复制两份仍满足其全部字段。对实际构造再归纳，起始仅一根，`saveDeck` 替换同一原串，其他串保持。每轮只消费旧叶一次，快速域及完整域用 [Space.uniq](../../../Space/Factors.lean) 按首次出现保留不同标签，部分叶补集与已处理项不交。每个新节点从日志剥去末标签可唯一恢复父路径和末标签，因此不可能由另一父叶或另一标签再次产生。原始位置与重数由正规形原域保留。此处唯一性是对可达构造的数学复核，未把 `Good.partition` 解读成 Lean 已证明任意树都无重复。
- [FrontierTrace](../../../Protagonist/FrontierTrace.lean) 的 `counted` 以实际 `miss` 票增量计费。`advanced` 另按 `pick` 对应的 `Init.fetch` 缺项计根，并给出游标与优先队列长度等式。`resumed` 利用已提交表查值不变，换版前结清本版票，换版后票数重置、游标不变。`Trace.of_run`、`Trace.balance` 和 `Trace.once` 合成成功工作后缀。旧键在起点已存在时，后缀实际票内未中为零。记录操作可拼接，临查、失败、另开不混进该成功链。
- 若绕开请求多执行一条旧边并丢弃结果，值等式和票数仍可成立。因此必须再由[独立探针](Trace.lean)与[重链接驱动](trace.py)对照正式调用、票据、节点和地址。还要检验注入旧边、丢弃兄弟、重置地址、切点恒未知四种错误能被发现。不能以两次回复相同代替这一步。

## 适用范围与剩余代价

单个 `work` 仍领取一项。优先项现在按原串合并，完整访问可返回超出基准页深度的已存见证。证明不要求与旧实现同一额度同一顺序首发，也不承诺每一页都增加结果。新票按来源和位置登记，逐边身份另看完整键，不能把空的 `address.path` 当成逐槽历史。旧快速轮留下的部分叶可能要等到足够晚的完整原串页才继续。公平性给出有限到达证明，没有实际耗时上界。

已完成的正向操作不重复，仍会检查保存的日志、匹配观察和查找列表。`finish` 会扫描该串全部状态，`saved` 与 `routes` 可重复加入同一命中，候选树也会保留暂时不适配的节点。这些操作需要时间和内存。不能据零重搜声称常数开销，也不能把持续追加且从不让任何版本稳定的情况解释成某一旧版本已经枚举完成。
