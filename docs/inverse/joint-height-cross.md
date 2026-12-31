# 逐串高度的独立复核

复核对象是[逐串高度](joint-height.md)中的 A、B、J、H。以下从实际原边计数，允许相容段从一批中途开始、在公开结果发布前停止，也允许起点之前有未通过审阅的边。比较对象是同一原串的所有成功后缀。证明不借用“良基所以有统一自然数界”这一不成立的推断。

## 哪些边可以静默

取 [GameReach](../../lean/Rules/Reachability.lean) 起点 s。s 的真实完整行上取 L、D、R、X，节点表长 N 计入同键的不同守卫。L、D 对每步由 [limit_fixed](../../lean/Rules/ProgressLimits.lean) 保持，R、X 由 [issuers_unchanged 所用的配置写锁](../../lean/Rules/ProgressPrice.lean) 保持。目标由 [intake](../../lean/Protagonist/Input.lean) 受理，因此有一个或三个合法主人公席。对任一末态满足 fits 的成功后缀，由 [visible_step、group_step](../../lean/Protagonist/Observation.lean) 反向取前缀，每个中间点也满足 fits。故

    M = Σᵢ (目标列 i 消息数 − s 的 i 列已观察消息数)

的各差数非负。按[正式追加](../../lean/Calculus/Machine.lean)，canon 每条只改内容，任何一列新增消息的边至少花费一。多个席同报、一步多报只会增加花费。[组生成](../../lean/Rules/Protocol.lean)在授权投影后删全零行，不存在新增一组而各列均未收到消息的例外。删掉 b 条有报边得到至多 b+1 段，b ≤ M。若起点已经不满足 fits，则无须用差数推长度，直接无相容尾。

在一段无报边中，不能假设所有边都有效。逐项查 [policy](../../lean/Rules/Round.lean)、[reviewStep_iff](../../lean/Calculus/Policy.lean) 与 reachable_modes。在实际原路的任一非终局点审阅域有定义，未列的作用点原边都保留。列出的两点只需分别分析被排除的原值。

- [200](../../lean/Rules/Friendly.lean) 两个菜单共享结束与树选项，差集限于友好项。原值第一格为“友好”，由 sixMessage 走 [announcement](../../lean/Rules/FriendlyDeclaration.lean)。其“参数”可只给一席，但[全席常量](../../lean/Rules/Constants.lean)覆盖每个主人公，“友好声明”即在当前步发表，后来的接受或拒绝不影响可见性。
- 同查友好与妹妹外层的 finishAt。219 两菜单均有放弃。加槽的 pureRise 为真、请求为空且旧表为空，代入 [allow](../../lean/Rules/Retry.lean)，拒绝恰需 WM 且当前槽值 x ≥ 30。[缺槽读取](../../lean/Rules/Stock.lean)得零，排除了无槽情形。219 的 riseOrReturn 不写槽，wantsRise 为真时只接本上下文的 233。该步 risePatch 由 mapMeter 将实际槽值写成 x+1。[snapshot](../../lean/Calculus/Machine.lean) 和 [install_frame](../../lean/Calculus/Access.lean) 保留该步起点的 x 供冻结侧读取。两侧的[槽行](../../lean/Rules/History.lean)各唯一，按[自然数文本](../../lean/Calculus/Operations.lean)转换，x 与 x+1 不同。delta 发全席盘面，publish 调序和加组都不会删去这条消息。审阅用的满槽阈值不截断发布值。

故终止于私有 219 之后、233 之前的段是必须防守的截断方式。不需要这样的段真的存在，只需对任一静默段容许最后一条非有效边。剥离后是连续有效段，可按 Leg 计数。将段的起点视为原路可达点已足够，不要求从开局到该点皆为有效边。

## 界点外的上界

依 [Leg 的来源条件](../../lean/Rules/ProgressLeg.lean) 计数，进入界点的边仍可属于前一段。一次[妹妹内调](../../lean/Rules/FriendlyGiftSibling.lean)的出边后，若能在本段又以妹妹内调为源，则两次之间正构成 sibling_ne 的 Leg，包括零长情形，矛盾。因此以这条出边为界至多有两条子链。对任一子链，[inside_drop](../../lean/Rules/ProgressFinite.lean) 和 [heights_graph](../../lean/Rules/ProgressHeight.lean) 只允许降高或同地址的 repeatKeys 自环，终局无出边。收缩连续自环后各来源地址互异，每个都是实际节点表中的键，故至多 N 个。此论证不要求不同地址有不同的数值高度，也不要求前后两条子链无重合。

查 [EventRank](../../lean/Rules/EventRank.lean) 与 [triggerNodes](../../lean/Rules/DeathTrigger.lean)。自环读旧 sermons 大于一，写旧值减一。为防起点已经在重入途中的漏洞，还须证明全原路每一处该数都至多 R+1。

1. [初局](../../lean/Rules/DuskFlow.lean)与轮重置写零。除减一外 triggerPatch 从 deathOrigins 筛“布道者”取长度，自动和可选后提交都用该式。
2. [初始冻结表与来源表](../../lean/Rules/RoundLayout.lean)为空。清除保持界。非空死亡来源由 [commitWrites](../../lean/Rules/DeathFlow.lean) 取冻结结果第一项的序列，逐死者写一行。G3.冻结死亡调用 G3.冻结请求，直接传请求的预写亦用后者。[跨边冻结](../../lean/Rules/PositionDead.lean) 包括异界提交、友好触发死亡和妹妹外层触发死亡，不需假设冻结和来源读取同边。
3. [resolve](../../lean/Rules/DeathBatch.lean) 在 living 逐卡收集死亡集合，替死、请求重数和耗护只影响判定，不展开出多行死者。由[可达实位](../../lean/Rules/Position.lean)及 [entities](../../lean/Rules/Invariant.lean)，实位键唯一且在制作名单外至多多出“临时工？”。即使来源跨步保存，也仍受同一 R+1 限制。

故每条子链的每个来源地址最多 R+1 个自环出边加一次外出，截断只会更短。整段非界点出边 ≤ 2N(R+2)+1 ≤ J。

## 界点的逐类复核

按[实际可行跳转](../../lean/Rules/ProgressRouteRank.lean)和 [ordered_decrease](../../lean/Rules/ProgressOrdinal.lean) 取四项前缀的字典序。相邻界点间包含界点第一条边及其后的 Leg。第四项之后的账单可用 [accounts](../../lean/Rules/ProgressRevisitAccounts.lean) 实例化，所需 Within 由 reachable_within 给出。四元组至多 4(L+1)·4(D+1) 种，严格下降离开的元组不能重现。相同元组唯一确定界点种类，且日内各关口的轮日相同，因可达轮日均未超过总额。逐项独算同元组块内的返回次数如下。

| 界点 | 同一块中能连续返回的上限及原因 |
| --- | --- |
| 轮初任意 | [hostCodes](../../lean/Rules/ProgressHost.lean)仅两个，[host_drop](../../lean/Rules/ProgressHostReturn.lean)严格降。 |
| 五任意 | [optional](../../lean/Rules/Passage.lean)点 53 经拒绝判定必选友好，fiveMessage 当步全席声明。粗图 returns 还列树提交，但 53 无此出口，[start_graph](../../lean/Rules/ProgressRevisitReturn.lean)亦排除它。仅余任意提交。 |
| 六友好 | 经拒绝判定的首边已全席声明。树分支即使只计给操作者的选择回执，[tree_selected、tree_debit](../../lean/Rules/ProgressRevisitTree.lean)仍在 200 核对并写入当轮当日键。225 才按账提交，226 清账。至下一次六友好，[charged_only](../../lean/Rules/ProgressRevisitGraph.lean) 和 [leg_debit 的路径分解](../../lean/Rules/ProgressRevisitLeg.lean) 保持 friendTree。故至多一次，不借助 225 的可见性。 |
| 九任意 | 仅有经任意提交的同块返回，与五任意使用相同的计数上界。 |
| 换日 | 通向登场后同关口再现必须日进，不能在同一块返回。 |
| 分流 | 经商议或手下初区必须轮进，不能在同一块返回。 |
| 答题 | [countLeft](../../lean/Rules/AnswerTable.lean)至多为题键总长。[复制与身份](../../lean/Rules/CastingExpr.lean)均逐个制作行映射，[题键](../../lean/Rules/Finale.lean)逐行生成一或两题。故至多 2R 次，不能把运行中增加的角色再算为制作行。 |

[任意提交](../../lean/Rules/ProgressPayment.lean)同关口返回严格消耗 actLeft。[receipts](../../lean/Rules/ProgressNewAct.lean) 按 D+1 个日数及两个阶段枚举。[issuers](../../lean/Rules/ProgressPrice.lean) 最多为丧尸一、实体 R+1、y 一及 x 的 X 项。[stampList](../../lean/Rules/ProgressReceipt.lean) 对各开具者取 [powerKeys](../../lean/Rules/ProgressStamp.lean) 十三项，重复开具者也已计入。Friendly.firstNodes 有三个节点，两处 finishAt 各有六个直接节点，另各接五个 triggerNodes。故 13 ≤ N+1，任意提交可返回次数 ≤ 2(D+1)(R+X+3)(N+1)。各上限均 ≤ A，连块首界点共 ≤ A+1 个，整段界点数至多 B。

## 反取与适用范围

若剥离后的段有 g 个界点出边，则非界点出边至多分为 g+1 段。包括容许剥离的一条在内，每段总长 ≤ B+(B+1)J+1。于是总原尾长度

    ≤ b+(b+1)(B+(B+1)J+1)
    ≤ M+(M+1)(B+1)(J+1)
    < H.

允许 b=0、无界点、仅一条被剥离边及恰停在最后一次同关口返回。此界还包括先全等、后继续若干无报步的尾。由 [back_iff](../../lean/Protagonist/IntervalComplete.lean)，在实际可达起点用此 H 可排除 Unfinished，肯定与 CanFinish 等价。固定某一首输入时必须取其成功后继的列游标和完整行，不能用首输入前的停支回答。若去除受理与可达限制，空授权或任意虚构的 sermons 不受本证明覆盖。本次独审支持上述数学界，不代替程序中实际采用 H、逐值调用次序与原域恢复的验证。
