# 第四层的 F/H 编址与读值复核

2026-12-30 22:27 UTC 取当前树的[原始解空间](../../../../docs/inverse/solution-space.md)、[FS 独审](../../../../docs/inverse/propagation-fs-review.md)以及 [ADR-017](../../../../docs/architecture/decisions/017-joint-protagonist-solving.md)、[ADR-019](../../../../docs/architecture/decisions/019-choice-order.md)、[ADR-020](../../../../docs/architecture/decisions/020-joint-propagation-scope.md)逐项比较。生产程序 SHA-256 为 `e7888239558c5835a0f2caeadc4f8fe09cbe66ad30e8ac4dd11ec2e8871dfb2d`。以下是复核当时的源码与证明边界，增补的证明未改生产算法。

## 三个量词范围

1. 原始解按一切有限 Unicode 串、原配置、同一串上的全部原始成功步和任意停点定义。单席及获准三席分别保留初见、完整消息和选择组。不同写法即使解码或剧本键相同，仍在各自输入上检查。U 地址负责全串，不可用它日后可命中来代替某次结构页删值的正确性。
2. F/H 的原生成项取同一 `makePlan` 得到的种子与结构、同一延迟名单和限度下，尚未施加 `restrictSlots` 的分支。排序键变化可能使重排后的页内号码变化。此处须保存同一份生成 JSON、各卡槽和来源写法，不要求全允位号等于受限位号。
3. 已建计划的真实页地址固定后，选择器、复核队列和发票必须在这个位置对照。单张票的完整停点结论允许尚未访问的成功续段作为余项。不能推成任意有限预算已经交齐所有键。

## 编址前的缺证和本次补证

[Schedule](../../../Protagonist/Schedule.lean) 的 `makePlan` 把许可传给 [Casting](../../../Protagonist/Casting.lean) 的 `Make.roles`。每个普通姓名先筛槽，再按域大小排序，最后作全分配及来源写法排列。因而 [FourthSelection](../../../Protagonist/FourthSelection.lean) 的 `fs_origin` 从受限页已有地址出发，单独不能证明过滤前的解仍能取得地址。[SlotSupport](../../../Protagonist/SlotSupport.lean) 的 `master_iff` 也仅把许可化为主谋属于推理域。

本次新增 [SlotPriorPermit](../../../Protagonist/SlotPriorPermit.lean) 的 `Joint.SlotPrior.permitted`。任取成功建成的计划、该计划任一延迟名单和任一结构、任一合法编址分解 `Decoded`，若该 JSON 通过初见，且有同一原史精确命中目标，则 `(base.sorted.map Prod.fst).zip d.sem` 中每个姓名与完整槽都通过计划创建时的许可。这里 `base.allowed` 可以全允，无须已经取得受限地址。`permitted_earlier` 还接受同授权同头、整列顺序及选择组均为前缀的旧目标，许可按旧首列、重放按追加后的完整目标。证明没有把另一席的观察拼进首列。

- [旧网证人](../../../Protagonist/SlotPrior.lean)固定同一个原配主谋，有同区见证即取同区，其余才取流言。证明原编号投影单射、主谋与编号不相撞、每张来源表及同轮配额表都有同一赋值的支持。以 `propagate_iff` 保持这份赋值，没有由单个值在不动点里倒推存在真实重放。
- [首列读盘](../../../Protagonist/SlotPriorPanel.lean)与[逐步差分](../../../Protagonist/SlotPriorReport.lean)从正式 F4 旧新表、唯一键、可见投递和原行排序恢复轮号、阶段⑤判定和旧侧活卡地点。初始空阶段和开局都不触发。取整条差分的前盘。每个数值行有唯一原键、正的新量和相异旧量。
- 旧 `Support.consume` 接受⑤出现的任何数值版图密行，新 `Plot.extract` 要求严格增量。任造旧值 3、新值 2 就能区分二者。因此没有直接复用新提取器的正差定理。[强制扣列](../../../Protagonist/SlotPriorForced.lean)、[任意扣列](../../../Protagonist/SlotPriorDirect.lean)、[其余写点](../../../Protagonist/SlotPriorOther.lean)逐项检查可达⑤的联合积、角色转移、规则、友好与死时。只有⑤可用的友好授权参与，不把⑥神灵等扣版图的分支混入。[正差定理](../../../Protagonist/SlotPriorRise.lean)另核护卫种类、实物唯一性、三枚上限、清筹与未写入，得到旧判定命中的实际格必严格增加。
- [同轮账](../../../Protagonist/SlotPriorLedger.lean)调用原始⑤唯一增区及 108 提交来源。每个非同区点必有同一真实流言印记，检查提交前未用、提交后已记、尚未到 111 的过渡停点和跨日不清账。不同日不能各借一次同轮流言。许可前置守卫将名单限制到简单卡及延迟神灵、转校生，排除临时工、模仿犯、大人物和 UP主的例外原点。无增量、其他模组或其他规则、非主谋槽直接按函数定义保留。

本次从 `lean` 目录用 Lean 4.19.0 执行 `lake -f protagonist.toml build Protagonist.SlotPriorPermit` 成功。对 `permitted`、`permitted_earlier` 执行 `#print axioms` 均只取 `propext`、`Classical.choice`、`Quot.sound`。

## 其余链条与缺证清单

| 区间 | 本次确认证据 | 仍要逐项对接的条件 |
|---|---|---|
| 全允地址到许可地址 | [FourthRelocate](../../../Protagonist/FourthRelocate.lean) 的 `change_domain` 以每个解码的 `Permits` 为前提，重排时把原卡、原槽和原来源写法一同搬运，结论保留同一 JSON。新定理与该前提同型 | 优先把 `permitted` 或 `permitted_earlier` 实例化到 `change_domain`，再用 `Plan.family_eq` 还原实际页。旧页须取得同一版来源与真实前缀。仅有 `Built` 不能推出任意两份目标存在前缀。 |
| 已定位页内的选择 | [Fourth](../../../Protagonist/Fourth.lean) 的 `located_address`、`capacity` 从原地址取同一解码、配额与匹配。FS 的 `fs_given`、`fs_origin` 已从真实初见、可达和全部命中构造同一持有者与资源路径 | [FourthModule](../../../Protagonist/FourthModule.lean) 当前 `Reading.tables` 已接获配、揭示、放置、字母、G6、G9、事件准入、区域、失败和愚者。复核时 `Conditions.effect` 仍要求每个真实事件的 `opening` 和 `FakeOK`。须继续解除 `all_origin` 的 `Checked` 前提。 |
| 生成 JSON 到发票原串 | [CastTransfer](../../../Protagonist/CastTransfer.lean) 证明主人公首见不读取制作秘密。若两 JSON 的 `Casting.decode` 相等，则同一状态上的 `Start` 等价，`original_wire` 可双向搬运同一标签串 | 最高优先并行补 `Json.parse j.compress = .ok u` 与 `Casting.decode j = Casting.decode u` 的实际生成域证明。不可假设任意 JSON 的内部树表示相同，也不可只看 `Key`。已有 `OriginalHistory` 可取得解析成功，但仍须证明读值一致。 |
| 已实际发票的初态、前沿与停点 | [EntryPartition](../../../Protagonist/EntryPartition.lean) 的 `accepted`、`ticket`、`stop_iff` 和 [FourthReady](../../../Protagonist/FourthReady.lean) 的 `Ready.execute` 从实际缓存和真实原串得到 `Session.one` 结果，分割为本次命中或有精确投影的未访续段。优先串与 U 原票另有直达定理 | `Ready.fs`、`Ready.generated_page` 还需当前领票位置、已定位地址与上行读值桥。不能把单票定理写成所有时刻已枚举完毕，也不能由 F/H 反推一切原串都有结构页。 |

以上结论只记录证明的量词与缺口。旧的有限差分和旧发布失败仍保存在[上一轮独审](ReviewFourth.md)，本次不覆盖，不运行发布复验。
