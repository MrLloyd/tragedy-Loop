# 四席正向模型的证明索引

只查验收入口可先读[证明阅读顺序](proof-order.md)。维护一条规则时，先查事实对应的数学式，再查受审表达和适用的定理。维护求值、调度或协议时，从下表反查需要保留的等式和量词。本文按 [ADR-002](../../../docs/architecture/decisions/002-math-layers.md)、[ADR-006](../../../docs/architecture/decisions/006-executable-model.md)、[ADR-007](../../../docs/architecture/decisions/007-rule-algebra.md) 区分证明对象。范围限于四席九配置的独立正向入口。

## 从条款到命题

|层次|查什么|如何判断改动是否成立|
|---|---|---|
|事实与数学|依[来源政策](../../../facts/canonical/source-policy.md)查原文，核对[制作](../../../docs/math/foundation/config.md)、[状态与观察](../../../docs/math/foundation/state.md)、[常量](../../../docs/math/foundation/constants.md)、[结算](../../../docs/math/forward/algebra.md)、[流程](../../../docs/math/forward/flow.md)、[卡牌](../../../docs/math/forward/cards.md)和[模组](../../../docs/math/forward/modules.md)|先独立推导定义域、时点、可见对象和结果。对有歧义的解释保留能区分两种读法的反例。见[制作与流程](review-flow.md)、[能力](review-abilities.md)、[模组](review-modules.md)、[WM 裁定](wm-review.md)。Lean 从已选定义起证，中文解释仍由人复核。|
|数学与实装|从[条款绑定](binding-index.tsv)按原键找到实例、实参和表达路径，在[表达图](expression-graph.json)及 [Round](../../Rules/Round.lean) 核对调用处|核对实际引用、读写权限、域、守卫、写入、消息和续点。再查[逐项见证](witness-index.tsv)。静态值核对、局部代入、合法历史、定理、构造说明分别计数。局部代入本身不推出可达，有限历史不推出全称命题。|
|实装与证明|[入口](../../AlgebraMain.lean)把同一份 `Round.program`、`Round.extra`、`Round.policy` 传给 [Driver](../../Rules/Driver.lean)。[证明汇编](../../CertifiedRules.lean)从同一套定义导入证明|规则本体是[封闭语法](../../Calculus/Syntax.lean)表达的数据，交由[统一求值器](../../Calculus/Eval.lean)解释。证明和协议各自依赖模型。规则不能借协议、审阅脚本、旧实现或宿主回调补算。|

[共享数学基础](../../../docs/math/README.md)也约束求解器对行动、历史和观察的解释。以下定理没有验证求解器、旧 Python 调用方、离线页或分席服务。

## 先固定可达集和边

下表声明省略顶层 `Rule.`。记 `P = Round.program`，`X = Round.extra`，`Q = Round.policy`。以 [GameReach](../../Rules/Reachability.lean)、[原始单步](../../Calculus/Machine.lean)、[有效单步](../../Calculus/Policy.lean) 为准。

```text
R(c,s)     ↔ ∃ a, Flow.beginGame P X c = .ok a ∧ Machine.Reach P a s
S(s,l,t)   ↔ Machine.step P s l = .ok t
E(s,l,t)   ↔ Machine.reviewStep P s Q l = .ok t
E(s,t)     ↔ ∃ l, E(s,l,t)
```

`Reach` 由起点及任意一次成功的原始单步扩张，包含零步、自动步和后来会被有效域排除的选择。每次声称“可达”都量化任意制作输入 `c` 与满足 `R(c,s)` 的任意完整状态 `s`。辅助不变量、库存合法、阶段入口及未来能推进都须从这些前提导出。对任意程序成立的通用引理另列其局部条件。

## 34 个受审定理

下列名字对应 [Evidence.lean](Evidence.lean) 中的 `proofs`。链接指向定义文件，[发布清单](release.json)保留声明的类型、体的摘要、直接依赖和传递公理。各节另列独立书写的验收命题，便于检查是否悄悄缩小了量词。

### 制作、保持与进展

|声明|前提与结论|
|---|---|
|[Invariant.installed_verify](../../Rules/Certified.lean)|对安装的具体程序，`verify P = .ok ()`。通用[检查](../../Calculus/Check.lean)的 `check_sound` 从库检查成功推出封闭性。检查通过本身不保证每个非终局有边。|
|[Installed.starts](../../Rules/Installed.lean)、[History.launch](../../Rules/PrefixLaws.lean)|任意输入存在成功初态，当且仅当解码得到满足 `Casting.Valid` 的制作。若 `Casting.parse c = .ok r`，则成功初态存在、唯一且满足 `Inv`。|
|[legal_prefix、reachable_H、reachable_inv](../../Rules/ReachableInvariant.lean)|每份解析成功的制作有成功初态，且从它可达的所有状态均满足 `H`。后两项从任意 `R(c,s)` 推出 `H`，再投影出 `Inv`。|
|[reachable_modes、reachable_progress、reachable_effective](../../Rules/Reachability.lean)|对每个可达且 `outcome s = none` 的状态，同时给出 `Progress`、`Ready` 和 `ReviewedProgress`。分别存在原始成功边及有效成功边。|
|[reachable_descent](../../Rules/Reachability.lean)|对每个可达状态和任意 `S(s,l,t)`，若 `l.mode = .auto`，则 `stateRank Finale.weights t < stateRank Finale.weights s`。秩见 [FinaleCost](../../Rules/FinaleCost.lean)。|

沿[保持证明](../../Rules/Preservation.lean)查[不变量](../../Rules/Invariant.lean)。`Inv` 含结构、未启用量、段界、位置、库存、行动牌、时钟、字母、光标、引用、已提交集合无重共 11 项。`H` 再含轨迹、余量、待办和末端约束。独立验收 [Invariant](Invariant.lean) 逐项取出这 15 个结论，[Progress](Progress.lean) 直接量化成功边。

库存证明的关键依赖是 `Ledger.reachable_stock`。它从[位置](../../Rules/Position.lean)和前驱库存，按[请求产生处](../../Rules/RequestGraph.lean)反查每个真实提交。尤其要复核[轮日与行动牌](../../Rules/FlowRequests.lean)、[强制及任意能力](../../Rules/PowerRequests.lean)、[友好能力](../../Rules/FriendlyRequests.lean)、[事件](../../Rules/EventRequests.lean)、[死时](../../Rules/DeathRequests.lean)与[冻结收支](../../Rules/EventStockGraph.lean)。改动发起条件时，单证写后余额非负不足以覆盖这条依赖。

### 历史、消息与协议

|声明|前提与结论|
|---|---|
|[Machine.deterministic、Machine.exclusive、Machine.terminal](../../Calculus/Laws.lean)|任意程序中，同状态同标签的成功后继与末事件唯一。同一成功枚举中的任意两个标签模式相同。已有胜负时域为空且无成功步。|
|[Space.Safety.exact_event](../../Space/SafetyExact.lean)|任意成功单步恰追加一个含标签、消息、后盘和后光标的事件。每席新增观察恰为该事件的消息投影，同一输入的消息唯一。|
|[History.domain、History.from_log、History.cut](../../Rules/PrefixLaws.lean)|可达时，原始域成功返回空列当且仅当已有胜负，每个标签在域内当且仅当存在成功步。`R(c,s)` 当且仅当能从成功初态按 `s` 自身日志的标签重放到 `s`。对任意程序的空日志起点及可达终点，所有合法截点均能重放出原前缀，且每席在截点及之前的观察相同。|
|[Protocol.StateView.read_append](../../Rules/StateView.lean)|任意两段事件串拼接后整读，等于从前段读取结果开始逐条增读后段。|
|[Driver.successors_page、Driver.pages_join](../../Rules/DriverProof.lean)|规范化成功得到节点时，任意偏移和页长对应的逐项执行结果等于完整标签逐项执行后切片。任意相邻两页拼接等于等长整页。|
|[Driver.explicit_exact、Driver.expanded_replay](../../Rules/DriverReplay.lean)|任意程序和起始会话，显式运行成功可还原为等长原始重放，制作不变且输入追加到标签列。自动补步运行成功时，其实际标签后缀可显式重放到同一会话，去掉自动标签恰得原输入。|

复验 [History](History.lean)、[Replay](Replay.lean) 和 [ReviewPrefix](ReviewPrefix.lean)。后者另证初见沿原始路径不变，固定状态下非 J 席初见与传入的秘密制作参数无关，以及合法截点的协议观察与继续重放一致。`PrefixReview.same_trace` 要求相同制作和完整标签串，仅末盘相同不能套用此结论。

### 有效选择与整场终止

|声明|前提与结论|
|---|---|
|[Friendly.Evidence.Log.witness_history](../../Rules/FriendlyReviewHistory.lean)|给定第 200 点可读快照及候选读取见证，编码的历史行等于该候选在完整过去上的投影。|
|[Friendly.Evidence.full_scan、Friendly.Evidence.reviewed_iff](../../Rules/EffectiveExact.lean)|可达且光标为“六友好”时，对任意值，保留行与完整历史的资格判据等价。对可达且规范化得到节点的状态，任意 `E(s,l,t)` 当且仅当 `S(s,l,t)` 且该标签满足有效判据。两侧的后继是同一个 `t`。|
|[effective_well_founded、effective_no_infinite](../../Rules/Termination.lean)|每个原始可达状态满足 `Acc Progress.Rest s`，其中 `Rest t s` 即 `E(s,t)`。从任意这样的状态开始，不存在每步都是有效边的无限序列。|
|[effective_stuck_iff、maximal_ends、every_game_ends](../../Rules/Termination.lean)|可达时无有效后继当且仅当有非空胜者列。从任意原始可达前缀开始，对任意 `run : Nat → State`，只要有有效后继时都实际走一条有效边，就存在首个有胜者且无后继的时刻，此前每步均未终局并沿有效边前进。最后一个定理将起点专门化到任一解析成功的制作。|

复验 [Effective](Effective.lean) 和 [Termination](Termination.lean)。前者展开第 200 点结束、御神木或未被拒绝后缀排除的声明，第 219 点放弃或符合 WM 槽限的加槽，其他点保持原始边。后者沿[重返段与预算](../../Rules/ProgressRevisitAccounts.lean)检查每条有效后继。原始自动边下降与有效整场终止是两项命题。[原始无限重试](infinite.md)仍然存在。整场结论不要求预设步数上限，也没有断言玩家停止输入后会自行结束。

### 同批置换与资源

|声明|前提与结论|
|---|---|
|[SameBatch.preserving](../../Finite/BatchOrder.lean)|若两个计算次序互为排列，且覆盖 `range n` 恰各一次，则带来源号的计算项互为排列，保留长度与键唯一性。|
|[Space.submit_perm](../../Space/Exchange.lean)|同一分配、已用键和池，冻结时标及前盘相同，来源与请求分别互为排列时，成功提交到任一指定后池的命题等价。|
|[Ledger.balance_perm](../../Finite/StockBalance.lean)|两次读取的旧库存、扣项、加项分别互为排列且两次余额求值均成功，则结果互为排列。|
|[Ledger.any_order](../../Finite/StockTransferLaw.lean)|请求可排列为一项单位转移加若干普通项时，令旧量为 `n`，普通扣量为 `d`，实转量为自然数上的 `min (n - d) 1`。给出收入项排列与源余量等式。|

从局部引理到实际规则有两处易漏。其一，[同批证明链](events-order.md)将独立计算的排列经收集、写入、执行、重放接到 [SameBatch.through_observation](../../Finite/BatchChain.lean)，保留完整历史、域、投影和胜负。此处不能任意交换输入标签或有序阶段。其二，[ReviewTransfer](ReviewTransfer.lean) 的 `TransferReview.transfers` 从可达及“五提交”光标推出四个实际列的形状和至多一项同种单位转移，再应用收支定理。`generated` 覆盖任意可达原始成功步的请求。[ReviewFailure](ReviewFailure.lean) 另证可达“任意提交”处死亡请求为空或失败标志为假。

## 复验与版本辨别

从仓库根目录在 PowerShell 运行。已有本版构建产物时，可单独运行相关验收文件。

```powershell
$env:PATH = (Resolve-Path .tools/lean-4.19.0-windows/bin).Path + ";" + $env:PATH
Set-Location lean
lake build
lake env lean audit/algebra/Progress.lean
lake env lean audit/algebra/Evidence.lean
python -B -X utf8 audit/algebra/verify.py --strict
```

1. [Evidence](Evidence.lean) 还读取 9 个执行声明 `main`、`Round.program`、`Round.extra`、`Round.policy`、`Driver.handle`、`Driver.serve`、`Machine.step`、`Machine.reviewStep`、`Flow.beginGame`。核对直接依赖时看类型与声明体用到的项目常量。传递公理另行递归收集，仅允许 `propext`、`Classical.choice`、`Quot.sound` 的子集。
2. [严格检查](verify.py)重新构建并运行独立验收，用清单复核这 43 个声明及 47 项 `#print axioms` 输出。后者与 34 个定理有重叠。还校验程序、输入、来源、见证和实测记录，拒绝漏证、缩小量化、占位及清单篡改。若需重做路径实验，另按[可达性验收](acceptance-reach.md)复跑。严格检查对已存实测记录核验版本、摘要和关键统计。
3. [发布验收](release.md)说明独立构建、切换和信任边界。旧 [Induction](../Induction.lean)、[Acceptance](../Acceptance.lean) 和[不变量记录](../invariants.md)对应 `legacyForward` 的历史候选。日志中的 33/39 和三项未完成全称义务属于[冻结基线](baseline/README.md)。查原任务去向用[交接表](baseline/handoff.tsv)和[迁移表](baseline/migration.md)，判断本版证明以本版受审声明及独立验收为准。
