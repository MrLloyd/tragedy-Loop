# 制作槽桥接复核

本轮只核 3.2、3.4 的制作分项。沿用[核签](../../../../docs/inverse/joint-reuse-signoff.md)、[冻结表示](../../../../docs/inverse/joint-reuse-fixed.md)、[关系证明](../../../../docs/inverse/joint-reuse-relation-proof.md)、[复核](../../../../docs/inverse/joint-reuse-relation-check.md)和[绑定](../../../../docs/inverse/joint-reuse-relation-bindings.md)。按[上一项](slot-check.md)对照现树与[基线复算](recheck.md)。Git 拒绝跨所有者读取历史，未独立认证 d6955f0、5d2a838、cdce493 的提交对象。没有修改 Git 配置。

**结论**　[条件证明](../../../Protagonist/SlotBridge.lean)已将 Bridge 的四个结论缩到实际读取、角色去重比较与获配子式读数。尚不能在 Lean 中仅从 parse 成功无条件调用。保持 [checked](../../../Protagonist/SlotRelation.lean) 的未知分支，未启用剪枝。

## 来源与逐项推导

按[原定义](../../../../docs/inverse/solution-space.md)逐 Unicode 原串取 decode 与 Valid。单席或明示三席的相容性仍由同史消息及选择组决定。本项只研究候选制作的局部必要条件。遵循架构 02、05、09 及 ADR-002、006、007、017、019。新证明只导入 SlotRelation，无主持数据、UI、决策器、调度或入口依赖。

1. [F2](../../../../docs/math/foundation/config.md) 对普通非平民和成对面按整槽计数。截顶保留贡献规则和数量，未截顶按贡献分开，LL.R9 另加。背面不另占卡，正面平民有背面仍参与。局外人与模仿犯在普通分配外，复制的限制另查。临时工占卡，临时工？不得制作。BTX+ 的 t 在分配后覆盖，不能从覆盖后的身份重算库存。
2. [槽表达](../../../Rules/CastingExpr.lean) 的 capped 将 group 转袋，split 用单元素袋。[获配](../../../Rules/CastingConditions.lean) 对显式来源用 mask，省写用同整面的 sourceTypes 首项或空袋。非 normal 必须空来源。[根校验](../../../Rules/Casting.lean) 另查歧义。普通单面平民在 Formal.resolved 中直接读为空袋，其余普通卡才读 source。故需核对剔除标准平民后所得列正是左列。allocation_shape 用定义等式锁定原绑定、左右 mask 及比较节点。
3. 抽象袋相同不能推出任意两份原列表相同。最短示例是两个不同来源互换。这里有更强的正式条件。[求值器](../../../Calculus/Operations.lean) 的 cast bag 使用 V.pack，Binary.eq 比较整个 V。compared 从外袋比较为真取得两条排列后的 V 列表逐项相等，借两次 mergeSort_perm 消去外层排列。mapped 证明两侧 mapM Make.slot 成功均是同一逐元素映射，故解码槽仍为排列，连内层来源顺序、重复项、数量与背面一起保留。不要求排序键单射，也未给求解器增加排序。
4. load_data 展开 Formal.load，得到同一行 F2.槽 经 Make.slot 等于 Make.loadSlots 库存、普通对列姓名等于 cards、sorted 上逐名 lookup 成功。read_size 仅凭读取和 Input.order 得长度，permits_all 逐卡归纳得许可。无须假设无重名。对整槽重排则须另证。Distinct 要求 F1.A 恰为同一名单的卡键列及 distinctSeq 长度比较为真。uniq_sub 与长度相同推出去重前后相等，distinct_cards 逆排列、逆卡键映射再过滤。lookup_mem 由无重名排除较早遮蔽，reorder 将按名查询映射到 Input.order 两边，恢复每一对的第二分量。若两张同名卡给不同槽，首次 lookup 会重复第一槽，长度正确也不够。
5. Evidence 要求同一行 Formal.values、F2.槽、readRows 成功，左列解码等于剔除标准平民的普通列且正式外袋比较成功。bridge 组合上述两次排列，库存中任意元素逆传到已过滤列，遂证净库存。原 padding 按卡数与必填数之差补标准平民，bag_iff 得 exactTest。support 通过 formal_iff 在同一原串上定位 decode、Valid 和 load，取该串两项读数，经 formal_pause 保留任意建表断点和两段出队后的行。仅限已定位的固定有效项和外部字典积内的行。U 的 effective 恒为未知，另用 universal 保留每个位置。
6. [restrictSlots](../../../Protagonist/Propagation.lean) 仅在 gainsOf 为空时由 unrestricted 直接改写为 allowAll。非空时 restricted 证明 FS.R3 配有序单项 FS.R6 的主谋须在 inference 域含该卡，其他分支按析取放行。要删值仍须证明同授权历史支持该原子及实际限制后的图排列，不能推广到任意 AllowSlot。

## 未闭合处

后续需从 legal_iff 的同一行展开 F2.Valid 各成功守卫，导出 F2.角色 的 F1.A 类型、去重长度及 F2.获配 的实际比较。对照辅助库前插公式与原调用的绑定、余库、字段视图及折叠顺序，逐卡证明 readRows 与 Formal.values 的过滤解码等式。还需证正式槽仅依赖 fieldRow 所保留的参数、两次加载同值、正式卡键与普通过滤一致及 load 全部成功。语法相同不自动给出这些求值等式。若出现完整合法原串违反对应，停止该分支，保存原串，按原定义重证投影、还原、重数和逐位置续行并独立复核后再核签。当前没有正式成功反例，也无整体验收或性能结论。

## 复验

根目录 PowerShell，Lean 4.19.0 在 PATH。两项严格校验、最小构建与[验收](SlotBridgeCheck.lean)均通过。

    .\openspec.cmd validate deduplicate-joint-rule-search --strict
    .\openspec.cmd validate implement-joint-rule-pruning --strict
    Push-Location lean
    try {
      lake -f protagonist.toml build Protagonist.SlotBridge:olean
      if ($LASTEXITCODE) { throw "构建失败" }
      lake -f protagonist.toml env lean audit/joint/reuse/SlotBridgeCheck.lean
      if ($LASTEXITCODE) { throw "验收失败" }
    } finally { Pop-Location }

[样本](../../../tests/configs.json)每项加首空格与尾换行，变体按验收代码分别序列化。成功串逐一比对 parse、decode、compatibleRow、F2.Valid、fromRaw、两项读数、图及 U/F/U 断点恢复。失败串逐一核 decode 成功、parse 和 validate 失败、获配与缺来源诊断及 checked 未知。普通卡数/必填数为 FS 4/3、BTX 3/2、BTX+ 3/2、MZ 4/4、MC 5/5、HSA 5/5、WM 6/6、AHR 7/7、LL 6/6。

- BTX 样本副线换为[妄想扩大病毒](../../../../facts/data/rules/081aa327f8b5d970.json)和[流言四起](../../../../facts/data/rules/5dfad689bca7fed4.json)，各传谣人一，BTX.I4 上限一。职员省写、R8/R11、R11/R8 均成功且读回 [(BTX.R11,1),(BTX.R8,1)]。两份 R8 或加一份 R11 均获配失败。
- MC 两个亲友交换名单位置后整槽随卡交换。第三卡省来源时获配通过但缺来源报错，改第四卡来源则获配失败。FS 重名及临时工？通过单查但完整拒绝，单面平民带来源连单查也失败。职员换临时工并追加局外人杀手和复制它的模仿犯，普通槽不变。另核 BTX+ 覆盖前平民和 AHR 三个成对面。
- 15 项新定理及 5 项既有定理的传递公理仅见 propext、Classical.choice、Quot.sound，allocation_shape 无公理。未构建发布程序。
