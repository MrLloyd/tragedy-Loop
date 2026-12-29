# 新版正向数学稿差异复核

本次从 `python -B -m verification` 报出的九份异版稿出发，逐项核对受影响的条款和观察。按 [ADR-002](../../../docs/architecture/decisions/002-math-layers.md) 与 [ADR-007](../../../docs/architecture/decisions/007-rule-algebra.md)，事实提供规则依据，数学稿定义正向转移，程序按这些定义验收，求解器只消费经授权的观察。复核只覆盖这次变化，不重签历史盲算，也不据此启用求解器。

## 九份稿件的用途

|文件|现行依据和核对结果|
|---|---|
|[foundation/state](../../../docs/math/foundation/state.md)|F4 分别定义实际结果公示和选择回执组。两者不能互相代替。截回时按整步取前缀。|
|[forward/algebra](../../../docs/math/forward/algebra.md)|G2 先验直接目的地单值，G3 由冻结盘算跟随域，G4 在原批收束时一次登记。前一段已发布的位置不计第二次差分。|
|[forward/flow](../../../docs/math/forward/flow.md)|G6–G8 规定分批时点、友好登记和事件权限。G9 与 G11 分别检查日末发狂、轮末胜负及跳轮。|
|[forward/cards](../../../docs/math/forward/cards.md)|妹妹与内层成人各用独立登记和后处理。AI 的公开日历选择与内部效果控制按调用方区分。|
|[forward/modules](../../../docs/math/forward/modules.md)|WM 巫师、AHR 童谣指定集及世界移动适用效果走尽条件。LL 沟通看接受边，轮回标志不等于完成后处理。|
|[coverage/closure](../../../docs/math/coverage/closure.md)|保持性与控制分类用现行 G3、G4、G7，须保留接受后中断的耗次和无升槽出口。证明方向与[机器核对](proof-adr019.md)一致。|
|[coverage/audit](../../../docs/math/coverage/audit.md)|来源交叉索引、Q1–Q3 反例及 WM 裁定仍适用。末段“此前的数学验收通过”仅记录旧版本。|
|[coverage/traces](../../../docs/math/coverage/traces.md)|作者推导的既有路径。WM 同因失败不另报，BTX 与 MC 的独立轮末失败另判。不能作为新独立计算的输入。|
|[coverage/blind-second](../../../docs/math/coverage/blind-second.md)|第二组历史盲算及后续勘误。第 50 行与末段曾对 WM 是否另报给出相反描述，按下面的独立复核以“不另报”为准。[旧对照](../../../docs/math/coverage/comparison.md)中“死亡后另批失败”仅说明内部分步登记。|

## 来源和容易混淆的分支

**公示与轮末。** [正文](../../../facts/text/articles/156717aa7f6b1574.txt)第 227、299、697 行和[医院事故 Q24](../../../facts/text/references/5d1ec028d9ca8bc2.txt#L57)要求保留全部已经成立的死亡，主死与失败同因时只告知主死。分组格式按[公示修订](../../../openspec/changes/fix-public-resolution-reports/design.md)。医院事故中实际主死且医生死亡，先发“同时(盘面,主人公死亡)”及对应两条消息。医生是关键人物则在死时追加失败要求，其他人无法从单独的失败公告识别该身份。军人挡住主死时，关键人物仍死便应报告失败。只有独立轮末原因且此前没有公开失败时，轮末再发一次。[死时逻辑](../../Rules/Dusk.lean)检查冻结后的实际主死位，[轮末逻辑](../../Rules/Cycle.lean)区分已登记与已公告。

在第二组 WM 的两轮中，首轮拒绝使槽由 0 变 1，次轮保留 1。医院事故导致医生和主人公同死，关键人物失败入账。神社密 0 未达 R4 所需的 1，巫师仍活，无独立轮末失败。两轮都只公示主死及死者盘差。对照 BTX 的 R2，医院密 2 已满足另一个失败谓词。MC 的 R5 则是学校密 0，首轮达阈值 0、次轮未达 1，只有首轮补发失败。三者内部终止要求和公开公告必须分别比较。

**选择和跟随。** [Q400](../../../facts/data/faq/bd92ec86ba1479f6.json)给出双临时工各自指定后同时结算。[孤守](../../../facts/data/faq/00443cb113e9a719.json)、[事件或能力移位](../../../facts/data/faq/e488b944c35faef0.json)、[从者身上的禁止移动牌](../../../facts/data/faq/8ae5650f365d2e29.json)分别支持直接指定优先、适用范围和派生替换。保留组串和实移先报来自 [ADR-019](../../../docs/architecture/decisions/019-choice-order.md)。④先报非从者实移，⑤⑦仅多选时拆开。两名对象同到一处仍应保留两个卡选项。若以已移后的同区关系重算，离开的对象会凭空消失。解空间匹配还须保持同一切点的联合关系，单席展平不足以恢复跨席次序。

**友好与权限。** 正文第 196、204、440–445 行区分效果体和后续。按[第二轮实施决定](../../../openspec/changes/prove-joint-stage-boundaries/design.md#第二轮实施决定)，友好耗次提前到未拒边，覆盖原耗次时点。拒绝、接受后锁胜或中断、零盘差走尽三种情形的登记和后处理次数分别为 (0,0)、(1,0)、(1,1)。[WM 再试](../../../facts/data/faq/1d4cce2a3c38c8ec.json)保留原始再声明；有效域仍由 F8 单独过滤。AHR ⑤傀儡 AI 的日期、外层及 E7 嵌套参数均归 J，旧设计表 05–11 仅供权限对照。⑥普通 AI 走队长权限。

**WM 日末和巫师。** [通常揭示](../../../facts/data/faq/16c950ce6c02107b.json)、[异界人](../../../facts/data/faq/5d0ace70688ceb50.json)、[AI 杀关键人物](../../../facts/data/faq/10462858a9fdbc8d.json)、[AI 自死](../../../facts/data/faq/ea2e733aaec236a8.json)与[结束后跳过可选项](../../../facts/text/references/07e7322795e9c687.txt#L130)共同区分强制揭示与可选升槽。末段结束时存活巫师先揭，已有结束要求则不询问升槽，自死不揭。日末结算完其他效果再以当前槽检查一次发狂。若提前结束跳过日末，仍依[WM 问答第六行](../../../facts/sources/faq-sheet/wm.json#L55)独立核对轮末。失败且槽至少 4 才跳余轮，受保护且无失败时直接胜利。
