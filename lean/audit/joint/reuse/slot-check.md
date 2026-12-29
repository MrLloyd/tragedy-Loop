# 九配置制作槽分项验收

本项依[核签](../../../../docs/inverse/joint-reuse-signoff.md)、[冻结表示](../../../../docs/inverse/joint-reuse-fixed.md)、[槽证明](../../../../docs/inverse/joint-reuse-relation-proof.md)与[复核](../../../../docs/inverse/joint-reuse-relation-check.md)，仅覆盖 3.2、3.4 制作槽。基线 4ace504，核对 d6955f0 及 5d2a838 的[原链复算](recheck.md)。不修改或启用发布链。

## 定理范围

[SlotRelation](../../../Protagonist/SlotRelation.lean) 的 Input.roles_eq 以定义等式展开 [Make.roles](../../../Protagonist/Casting.lean) 至 assign。board 原序取名，仅去局外人和模仿犯，库存按 p.slots 原序接差额个空来源单面平民。逐卡按原 y、有序 x、卡名、正背面调用 AllowSlot，按域长度用原 mergeSort，order 证明保留重数。传入临时工？时原函数仍会计入，故在建候选门处直接取未知，正式读取也拒绝该名单。不能删掉此卡再调用原图。复制及局外人在 assign 外拼接，BTX+ 覆盖不改变此库存，背面不另占卡。

exact_iff 把库存排列和排序后逐卡允许等同于 [Matching.Valid](../../../Protagonist/Matching.lean)。address 经 assignment_iff 对任一 shrink 给出匹配族地址存在的充要条件，不声称地址唯一、连续或两个 shrink 顺序相同。length_ok 与 necessary 经 keeps 保证任何这样的证人都通过容量及失败割检查。未固定分配只用这两个必要条件，未拒绝不推出存在。固定分配须另过 exactTest。固定结构失败只影响此出现，未知贡献要保留各套备选。

padding 和 bag_iff 在净库存前提下证明，排序后长度正确、去掉标准平民的整槽袋等于必填袋且逐卡允许，恰等价于固定分配通过。元素按 front、back、完整来源列表判同，包括顺序与重数。这里的净库存不含标准平民元素。要解释为[正式 F2](../../../../docs/math/foundation/config.md)，还须普通单面平民来源为空、非平民和成对面按获配解出来源并对齐槽内顺序。平民带背面仍是整槽。

## 正式读数与缺口

[allocationOK](../../../Rules/CastingConditions.lean) 检查普通卡有面、特例条件和非 normal 卡的空来源，只把 ordinary 且整面异于 common 的卡连同 source 放入 filled，按袋与 slots 比较。空来源走 sourceTypes、nth 和默认空袋。[完整校验](../../../Rules/Casting.lean) 另查缺来源、选择、角色及参数等。性别、复制限制、事件和覆盖合法性不能从图推出。

formal_iff 展开同一原串解析、decode、Casting.Valid、正式 F2.获配 查询和 Formal.load，后者以 F1.A、Make.loadSlots 与同一行 F2.槽 比对，复用正式 faceOf 和 source 表达读取普通卡，再按 sorted 名字取回。只重建 roles 所读字段，区域和延迟族占位，不能拿它重建完整剧本。formal_pause 在 Bridge 明列的净库存、长度、已解来源排列和允许条件下保持该真制作的行。正式来源袋相等不保证内部列表次序，尚未全称证明正式求值推出 Bridge，也未证明任意 allowed 对真历史成立。checked 对失败或桥接不合取未知，checked_safe 保证这一隔离读数不删任何原串，不提供提前剪枝。未从 matching 地址推出 labels、书写省略、完整合法制作或同史命中。

## 位置和恢复

沿用[观察层](layer-check.md)同层同位置 S 键。Block.paths 按原顺序保存来源、地址、原串与整项，C 为逐位置门，未激活填 ⊥，未知填 ★，U 即使附带失败图仍取未知。E 为其他字典全积。prepare 拒绝空字典列和重名，失败不得判无解。total、unique_tag、layer_scoped 核列和位置，witness 构造同一支持行。stable_row 与 fixed_iff 的反向只对本张表、有效位置、字典积内赋值和无衍生卡的固定项成立。partial_kept、unknown_kept、universal 分别保留有证分配的未定项、未知和 U。按路径取并，不混拼不同备选。

[队列](../../../Protagonist/Propagation.lean)按位置和外部积下标生成格，built、restored 保持原行序与重数，scan_safe 核任意行断点，paused 核建表和两段出队恢复。跨表必须由上游保证同版本、权限、深度、位置和共享字典一致，提供共同真行，增深重建。分组列在此仅自由补齐，不重新判断观察。

最早可在 Make.branch 已获得固定名单、loadSlots 和有证允许条件后、assign 前核图。现依赖方向经 ObservationLayer、Propagation 到 Casting，禁止从 Casting 反向导入。上游须另证地址覆盖、允许条件、顺序及工作量，保留正式逐边核验。全积规模乘路径数，每行还写全部位置，格内匹配和初域未切片。仅在小块和可省的后续展开足以抵消匹配及建表成本时值得实测。无性能、独立实现复审或发布结论。

## 有限实测

根目录 PowerShell，Lean 4.19.0。两份提案严格校验及下列最小构建与验收通过。

    .\openspec.cmd validate deduplicate-joint-rule-search --strict
    .\openspec.cmd validate implement-joint-rule-pruning --strict
    Push-Location lean
    try {
      lake -f protagonist.toml build Protagonist.SlotRelation:olean
      if ($LASTEXITCODE) { throw "构建失败" }
      lake -f protagonist.toml env lean audit/joint/reuse/SlotCheck.lean
      if ($LASTEXITCODE) { throw "验收失败" }
    } finally { Pop-Location }

[SlotCheck](SlotCheck.lean) 对[正式样本](../../../tests/configs.json)各一份解析并以 allowAll 核正式槽、来源、图与 Make.roles 首地址。普通卡数/必填数依次为 FS 4/3、BTX 3/2、BTX+ 3/2、MZ 4/4、MC 5/5、HSA 5/5、WM 6/6、AHR 7/7、LL 6/6。另核 BTX+ 平民及 AHR 三对面。MC 第三卡省来源时获配单查通过，缺来源报错，完整解析失败。改成第四卡来源则获配也失败。每例六位置含重复项、失败项、U、未知、部分项，三组序值乘二自由值，核旁路与恢复。构造图另查重数缺口、同正异背、错源、空表、允许与禁边、特殊卡及多个行争用同一槽。27 项传递公理仅见 propext、Classical.choice、Quot.sound。未跑长测或构建 Rules.Certified。
