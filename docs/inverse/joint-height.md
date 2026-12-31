# 使未决层末不再可能的逐串高度

承接[开尾的有限性](propagation-horizon.md)、[多次分歧](joint-chain.md)和[有限层反取](../../lean/Protagonist/IntervalComplete.lean)。下界面只问同一合法原串的任一已达原点 s 开始的后缀支持，不假设 s 是首日。不假设正向推进预算足够，也不假设单步最多一条消息。K 必须来自一次受理，至少一席，末态列和组均为其前缀。只计真实成功边。

## 一个保守的上界

取 s 的真实冻结配置中的 L=loops、D=days、R=roster.length、X=x.length 及同版节点数 N。前四项由制作固定，实际取 s.now 的未限制视图。记 M 为所有授权列尚未消费的完整消息数之和。令

    A = 2 (D+1) (R+X+3) (N+1) + 2R + 3
    B = 4 (L+1) · 4 (D+1) · (A+1)
    J = 2 (N+1) (R+3) + 2
    H = (M+1) ((B+1) (J+2) + 2) + M + 1

均用任意精度自然数。B 的用途是计算无公开推进的一段中界点间跳转的次数。N 也用于放大本版十三种任意能力印记的数量，本版 [Friendly.nodes](../../lean/Rules/Friendly.lean) 中 firstNodes 有三个节点、两组 finishAt 各至少六个，故 13 ≤ N+1。不得按 H 物化步号、搜索计划或栈，达到停点、矛盾或从同一限制找到存在行时即结束该支。

## 静默子段

整条相容尾中新增授权消息的步数至多 M。删去这些步后至多 M+1 个连续静默段。设其中一段有 r 步。从其末尾剥离至多一条边，余下皆为有效边。理由见[原始与有效域的两处区别](propagation-horizon.md)。200 的非有效友好声明必有全席消息。219 的非有效加槽若后面还接一条静默步则该步必须使已有 x 槽写为 x+1，违反静默。原始域在实际计算中不因此改动。对剩下的段按[七类界点](../../lean/Rules/ProgressLeg.lean)分开，任意相邻两界点的中间只有非界点。两端可有不完整段。

**非界点。** 按 [inside_drop](../../lean/Rules/ProgressFinite.lean)、[界点外图](../../lean/Rules/ProgressHeight.lean)，除妹妹内调外，节点变化必降高度，允许自环的只有死时再。除去自环至多 N 个不同地址。[妹妹内调](../../lean/Rules/FriendlyGiftSibling.lean)在界点外不能二访，故最多两段这样的链，另计内调出边一次。每个自环的 sermons 严格递减，见[重入](../../lean/Rules/EventRank.lean)。[初值](../../lean/Rules/DuskFlow.lean)为零，增写只由[死亡触发](../../lean/Rules/DeathTrigger.lean)数本批来源中的布道者。[冻结死亡集](../../lean/Rules/DeathBatch.lean)从活卡构造，逐卡至多一次，[实位](../../lean/Rules/Invariant.lean)的键唯一且属于制作名单或另增的临时工？。[来源](../../lean/Rules/DeathFlow.lean)逐项映射，不把替死、重复请求或角色数量再展开。故计数至多 R+1。以妹妹内调分隔后每条子链中占同一高度的源步不超过 R+2。J 足以覆盖任何一段非界点出边及内调。

**界点。** 根据 [eligible_hop](../../lean/Rules/ProgressRouteRank.lean)、[ordered_decrease](../../lean/Rules/ProgressOrdinal.lean) 和[账单下降](../../lean/Rules/ProgressRevisitAccounts.lean)，相邻两个界点的前四项 (loopsLeft,chapter,日余或零,turnOrder) 按字典序不增。较前项下降时，其后项可以复位，按四元组至多 (L+1)·4·(D+1)·4 种。相同四项时只有同一关口的返回可能。分流经商议或手下初区会推进轮数，换日的同关口延续会推进日数，均已在前四项下降。其余按同一四项的连续块计。

- 轮初任意的 hostLeft 至多 2，返回严格下降。[答题](../../lean/Rules/AnswerTable.lean)的 countLeft 不超过 2R，每个[制作身份](../../lean/Rules/CastingExpr.lean)在[题键](../../lean/Rules/Finale.lean)中至多表里两题，无运行角色扩表。即使在可问终点之后继续计入也成立。
- 五任意和九任意经任意提交返回，消耗[真实印记](../../lean/Rules/ProgressPayment.lean)。[actLeft](../../lean/Rules/ProgressNewAct.lean)的上界是天数 D+1、两个阶段、[可开具者](../../lean/Rules/ProgressPrice.lean)数至多 R+X+3 与 [powerKeys](../../lean/Rules/ProgressStamp.lean) 的积。五任意经友好拒绝判定的返回有[公开声明](../../lean/Rules/FriendlyDeclaration.lean)，不会在静默段内发生。粗图还留有五任意到御神木提交的过近似，实际 [optional](../../lean/Rules/Passage.lean) 及 [start_graph](../../lean/Rules/ProgressRevisitReturn.lean) 排除这一路。
- 六友好经拒绝判定的返回也有公开声明。即使不利用[御神木提交](../../lean/Rules/Friendly.lean)的点 225 发布是否可见，通向它的点 200 已要求同日同轮键未用且立即追加该键。点 200 的选择回执不能用作未获该席授权者的消息。相同四项时同轮同日，friendTree 不会删除该键。故至多一次这种返回。不从有效重试序的良基性直接推出自然数界。

所以每块界点数至多 A+1，总数至多 B。即使两端均不完整，仍至多 B 个界点出边和 B+1 段非界点出边，再补回剥去的一步。各段求和，任一相容尾长度严格小于 H。删去静默段的两端不能把同一额度跨消息复用，本界逐段重新取全额，故只增大上界。

## 等价和实际代价

由 back_iff，任意 k 层的肯定恰有真实成功全等尾或 k 步真实相容未终局尾。k 取 H 时后者不成立。任一真尾经过每层的同一输入与后继，因而保留。反向，保留若无真尾，反取即给长度 H 的相容原尾，与上述计数矛盾。固定首输入时，自它的真实成功后继起算 H，不能把父自身停支挪作该输入的支持。此处仍不把投影路径当作正式步或已命中。若输入未受理或不满足可达前提，只能援引任意有限层的必要性证明。本式不承诺枚举规模小，也不授权跳过未访值或改动发布门槛。
