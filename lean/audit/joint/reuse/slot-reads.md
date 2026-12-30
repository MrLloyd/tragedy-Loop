# 从合法制作到两项库存读取

[证明](../../../Protagonist/SlotReads.lean)和[验收](SlotReadsCheck.lean)只覆盖 3.2、3.4 的库存分项。沿用[核签](../../../../docs/inverse/joint-reuse-signoff.md)、[冻结表示](../../../../docs/inverse/joint-reuse-fixed.md)、[关系证明](../../../../docs/inverse/joint-reuse-relation-proof.md)、[独立复核](../../../../docs/inverse/joint-reuse-relation-check.md)和[绑定](../../../../docs/inverse/joint-reuse-relation-bindings.md)。按[架构](../../../../docs/architecture/README.md)第 02、05、09 节，证明只依赖联合求解器和正式 Space 求值安全性。未改变[原定义](../../../../docs/inverse/solution-space.md)的原串、历史、单席或明示三席权限及选择组，未引入主持资料或新入口。

## 同一行上的推导

1. 从 [legal_iff](../../../Rules/Casting.lean) 可对 parse 成功的同一行取 Valid。沿用[守卫反演](slot-valid.md)，firstProblem 须越过缺来源等诊断，获配与角色均为真。只由其中一项成功不能推出 Valid。实际需要的两个条件是 compatibleRow 和根查询给出的整库 check。granted 对布局归纳，首次命中只授权 0 的 now。readable 由逐项类型、有效性和 visible_lookup 得受限视图全部授权字段可读，不假设冻结行完整。
2. total 以 check_sound 和 [library_total](../../../Space/SafetyEval.lean) 取定位后余库、单位参数 true 和新环境中的成功值、类型、有效性。SlotValid.root 将其连同输入检查送回正式 query。stock 用[右列等式](slot-rows.md)把此值与获配比较的同一槽表绑定统一，保留原始左右列及整袋比较。columns 由 transfer 反传有效性并恢复左列独立查询，左右仅断言排列。以上均不以加载成功为前提。
3. [槽和自带身份](../../../Rules/CastingExpr.lean)分别定位至 assignment.drop 4 和 drop 5 后接 catalog。附参或局外人条件可跳过自带身份。执行时单位调用的求值由唯一性确定，跳过时 givenRead 直接以相同闭库和可读视图证明另起查询成功。两种情况均不要求先观察到该调用。序列元素逐项良型，原贡献的正背面均进入自带身份，LL.R9 追加项单独进入槽。
4. inventory 用[字段证明](slot-fields.md)的 Args 固定模组、主线、有序副线、变额和追加。loadSlots_of_reads 在投影行加载，SlotFields.inventory 返回原行逐项 mapM Make.slot 的同一库存。解码保留背面、每个来源及数量，不对重复项去重。局外人候选按本模组目录排除自带身份，BTX+ 另排因果残片。loaded 由 arguments 消去外部实参要求。五字段行本身无需满足完整制作布局。

## 调用边界

[Formal.load](../../../Protagonist/SlotRelation.lean) 先构造实参，调用 [Make.loadSlots](../../../Protagonist/Casting.lean)，再读原行槽并比较解码列表。上述证明闭合至该比较。load 仍要求 F1.A 无临时工？、Formal.values 成功且姓名列恰为原序普通名单。SlotValid.cardRead 已给无重名，不能代替这三项。任意 allow 可随结构载入，不能由此推出 permits 或[桥接](slot-bridge.md)全部条件。

prepare 对 structures 的每一项调用加载，尚不能把所有枚举项视为某合法行投影。[调度](../../../Protagonist/Schedule.lean)采用 [restrictSlots](../../../Protagonist/Propagation.lean)，非空增密线索下 FS.R3 配单项 FS.R6 的主谋限制仍须证明同授权历史支持及受限匹配。checked_safe 恒通过，不剪枝。未证保留 unknown，U 仍旁路。无新独立复审、整组验收、性能或启用结论。

## 复验

根目录 PowerShell，PATH 提供 Lean 4.19.0，提交号 6caaee842e94。以下两项严格校验、构建和五份检查均退出 0。

    .\openspec.cmd validate deduplicate-joint-rule-search --strict
    .\openspec.cmd validate implement-joint-rule-pruning --strict
    Push-Location lean
    try {
      lake -f protagonist.toml build Protagonist.SlotReads:olean
      if ($LASTEXITCODE) { throw "构建失败" }
      foreach ($n in 'SlotBridge','SlotValid','SlotRows','SlotFields','SlotReads') {
        lake -f protagonist.toml env lean "audit/joint/reuse/${n}Check.lean"
        if ($LASTEXITCODE) { throw $n }
      }
    } finally { Pop-Location }

新验收对九项声明逐一 #check 和 #print axioms。前八项仅 propext、Quot.sound，load 另有 Classical.choice。原行槽数/自带身份数为 FS 3/3、BTX 2/2、BTX+ 2/2、MZ 4/4、MC 5/5、HSA 5/5、WM 6/6、AHR 7/10、LL 6/6。逐项比对投影、解码和局外人，缺 x 时两读均失败。投影行两读成功但布局不完整，验证逆推不成立。

[字段验收](SlotFieldsCheck.lean)覆盖 FS.R5 数量 1、2，BTX 与 BTX+ 双源、WM 第二主线、LL 追加，以及遮蔽、缺字段和错型。[桥接](SlotBridgeCheck.lean)、[守卫](SlotValidCheck.lean)及[行验收](SlotRowsCheck.lean)复跑原变体。BTX 的[妄想扩大病毒](../../../../facts/data/rules/081aa327f8b5d970.json)与[流言四起](../../../../facts/data/rules/5dfad689bca7fed4.json)双源正反序及省写通过，重复 R8 或多一份 R11 被拒。MC 缺来源可通过获配但整体验证拒绝。样本仅作回归。
