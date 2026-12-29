# 新版正向证明复核

依据 [ADR-007](../../../docs/architecture/decisions/007-rule-algebra.md) 与 [ADR-019](../../../docs/architecture/decisions/019-choice-order.md)。[Q400](../../../facts/data/faq/bd92ec86ba1479f6.json) 给出双临时工各自指定、同时结算。授权组串、实移先报、友好登记时点和调用者权限取项目裁定，见 [F4](../../../docs/math/foundation/state.md#选择分组) 与 [G6–G8](../../../docs/math/forward/flow.md)。

## 机器检查

在当前 Lean 4.19.0 工作树运行 [verify.proofs](verify.py) 的十个入口通过。43 个受审声明中有 34 条定理。对照上一正式版（forward 摘要前缀 `002e9199d3`），声明根记录仅 `Rule.Driver.handle` 改变，增加 [groupedView](../../Rules/Protocol.lean) 依赖。传递公理原有 47 项保持，新增 3 项，合计 50 项，只用 propext、Classical.choice、Quot.sound 的子集。根的直接依赖和声明体未变时，间接引用的规则仍可能变化，故清单还需锁定源码、实装导出，并在干净构建上复核。

|义务|量词与独立检查|
|---|---|
|保持和推进|[Invariant](Invariant.lean)、[Progress](Progress.lean) 从成功制作与任意有限原始成功路径出发，检验未终局有原始步、有效步，以及任意原始自动边严格降秩。没有把可达后继满足不变量作为外部输入。|
|拒绝与终止|[Effective](Effective.lean)、[Termination](Termination.lean) 取真实 policy 和 reviewStep。从任意原始前缀排除无限有效继续，极大有效路径终于胜者。原始任意拒绝重试路径不受此结论约束。|
|观察与回退|[ReviewPrefix](ReviewPrefix.lean) 的新增 groups_append 对所有日志证明组串按整步拼接。groups_narrow 对任意前后席列和目标席证明取该坐标再删零等于直接单席观察。grouped_cut 从成功开局与任意可达状态，证明任意合法截回点重放后，所有更早或相同长度的 groupedView 返回值保持，含未授权请求的错误。|
|执行与回放|[History](History.lean)、[Replay](Replay.lean)、[ReviewTransfer](ReviewTransfer.lean)、[ReviewFailure](ReviewFailure.lean) 和 [Evidence](Evidence.lean) 随整版重查。核对的执行对象使用 Round.program、extra、policy，测试代码不进入正式运行。|

## 独立反例检查

在 Lean 中对 `Rule.Protocol.choiceGroups` 直接代入下列局部日志。每个数字或 J 表示一条仅该席可见的“选择”回执，参数一律为“医院”，括号内同一步。下表为实际返回。局部日志只检查投影，不主张每个构造都是可达游戏。

|日志|三席授权|单席 0|
|---|---|---|
|(0 0)|[[2,0,0]]|[[2]]|
|(0)(0)|[[1,0,0],[1,0,0]]|[[1],[1]]|
|(0 1)|[[1,1,0]]|[[1]]|
|(0)(1)|[[1,0,0],[0,1,0]]|[[1]]|
|(1)(J)(0)|[[0,1,0],[1,0,0]]|[[1]]|
|(J)|[]|[]|

第 3 至 5 行的跨席顺序在单席 0 下相同，不能拼接单席结果恢复联合次序。[联合求解器](../../Protagonist/Observation.lean) 的 groupsOf 调用同一投影，group_step 只证明列前缀保持，求解器的启用仍需单独验收。

## 实装逐项核对

- [DealMove](../../Rules/DealMove.lean) 的 settledPositions 先去掉从者移动请求，对完整 loc 计算公开位置。方向批有移动时先报，[⑤](../../Rules/Forced.lean) 与 [⑦](../../Rules/EventChoice.lean) 只有跟随域多于一项才拆报。⑤传入本次视作起点。follow 仍从原 loc、origins 及 moves 计算，空候选以单个空选择自动结清。[History](../../Rules/History.lean) 的两侧面板各取对应的 settledLoc 或 loc，故第二次差分以第一次已报位置为基线。[方向](../../Rules/Placement.lean)、⑤和 [⑦提交](../../Rules/Event.lean) 均清除临时公开表。
- [FriendlyDeclaration](../../Rules/FriendlyDeclaration.lean) 的自动和手动回应均走 acceptPatch，拒绝保留 friendUses 和 completed，接受立即登记，即使 lockedB 已锁胜。[Friendly](../../Rules/Friendly.lean) 的 completeRecord 按效果走尽时的身份处理，无重复耗次。巫师揭示独立于升槽，后者要求没有结束请求且没有胜者。
- [EventLayout](../../Rules/EventLayout.lean) 的 owner 在 AHR、⑤、调用三条件同时成立时优先选 J，再处理普通的队长例外。嵌套调用只替换轨道余段，沿用调用条件。上述逐项核对属于规则解释审阅，独立于通用的可达性和终止性定理，不能由定理数量推断规则来源覆盖。
