# 实现前的双向审查结论

主审依据 [范围](joint-scope.md)、[原始定义](solution-space.md) 和正式 Round.program 逐节复核。主审推导 [2.1、2.8](joint-proof.md)，制作和阶段作者分别交付 [2.2](joint-casting.md)、[2.3–2.7](joint-stages.md)。两者分别作 [覆盖审查](joint-review-casting.md)、[还原审查](joint-review-stages.md)，互查对方章节。另有 [正向反例](joint-fixtures.md)。记录对应整合案 2.9。

1. 对照 CastingWire、CastingConditions、CastingExpr。保留有序 x、名单与日历全排列、各来源袋的排列和省写形式。解码器要求的 origin 和非空身份的 back 即使为空也写键，LL 省略 d。额外可选键按解码后空值处理。从填槽袋反向给每行赋槽，截顶条件为严格超过。删边后的旧占用须先撤销，只有增广成功或可核的严格割才能作结论。三人两槽不可行不推广至含额外平民容量的情形。
2. 对照 Flow、History、DealGive、DealPlace 和 FinaleLayout。点 6 才发本人手牌，点 90 与 93 的资格、复原、C推理、整组判定按消息种类拒绝。确认每次放置时能从公开背面及本人紧随私信定位，后手至翻开数盘面序号为 4，最后一席为 1。未翻不能扣牌面，单希作用全体希望实例。对齐后的完整逐席相等与证人是必要发布条件。保留 Unicode 标量，文字的任意值不作控制标记。
3. 对照 Forced、Acts、Power、DuskRequests、Passage、EventOccurrence、Event、DeathScene。未知来源只排序。完整状态相同允许共享后继，任何更弱键都须另证。群众取实际版图密，普通评分按真实号；303 不登记。七现象需同时看完成和与登记后基点间的全部快照。核实 [同轮和跨轮](joint-fixtures.md) 的两方向，确认单看实际区域会误删大人物分支，前置约束限制普通名单、完整⑤前态、轮号和无其他来源。
4. 对照 Machine.edge_iff、record_project、reach_replay。固定制作固定层优先尝试旧命中不会影响从根的公平访问；依据失败的单份匹配、单个末状态、单个旧答案或预算耗尽都不能删去其他证人。每批只能从同一具体合法路径产生，反方向按原证人所在的有限格得覆盖。

经上述独立推导及复核，在给定正式规则和这些限制下双向数学证明闭合。该结论允许开始实现。对实际代码仍需逐项核对定理、实参、可执行依赖、反例和性能才允许切换。
