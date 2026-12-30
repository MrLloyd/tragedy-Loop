# 制作槽的五字段投影

依[架构](../../../../docs/architecture/README.md)第 02、05、09 节和 ADR-002、006、007、017、019，沿用[核签](../../../../docs/inverse/joint-reuse-signoff.md)、[固定表示](../../../../docs/inverse/joint-reuse-fixed.md)和[整槽关系](../../../../docs/inverse/joint-reuse-relation-proof.md)。[证明](../../../Protagonist/SlotFields.lean)只导入 [SlotRows](slot-rows.md)。只处理候选制作，未接主持表、界面、适配或决策。ADR-005、008、009、018 的权限边界不变。正式查询的 0 是制作公式权限，不表示获准查看玩家私信。单席或明示三席的观察及选择组仍由原链核对。

## 两次查询

对任意两行，Agree 比较 m、y、x、extra.b、extra.added 的首次 lookup，包括 none。visible 对行归纳，按键授予 now，过滤不改变这五项的首个命中。允许两个行都有缺项、遮蔽或额外字段。缺项与有类型的 null 不能互换。

covered 从[原库](../../../Rules/CastingExpr.lean)实际 locate 的定义及余库检查每个直接读和引用。槽读身份目录及贡献，自带身份读贡献，贡献读所选，所选读规则目录。两个 F1 目录按 m 筛选，所选用 y 与有序 x，变额用 b，追加用 added。y2、名单和覆盖对象不在闭包。深度四由两个根证书的定义归约核实，超深或悬空返回 false。expression 对表达式归纳，保留环境、绑定、条件和折叠，nested 在调用处换用真实余库和新参数环境。result 展开 [query](../../../Calculus/Access.lean)，两边共用全库 check、定位、单位输入和输出有效性及类型检查，只有受限快照不同。bothReads 得完整 Except 等式，含失败。没有假设快照相同。

## 正式调用

[parse](../../../Rules/Casting.lean) 成功经 Formal.parsed 得 Valid，其第一项已足够。typed 把逐字段布局映射与 lookup 交换，再由成员取有效性。rulesList 沿副线逐键解码，optNat、optRole 排除错误类型，仅余有类型空值或对应 just。arguments 构造 [load](../../../Protagonist/SlotRelation.lean) 的实际五项，atCall 以查找和解码唯一性覆盖任意符合 Args 的参数。投影行通常不满足完整布局。

inventory 从 [loadSlots](../../../Protagonist/Casting.lean) 成功反演两序列和 mapM，以 bothReads 接回原行。相同输入的同一解码保留正背面、槽序、袋内顺序和重复来源。反向 loadSlots_of_reads 从原行两项成功取正式输出检查，decodeSlot 从整面、可选背面及来源袋元素类型和有效性证明解码成功，decodeList 保留每次出现。无需另假定解码成功或库存相等。

load 直接展开 Formal.load。cardRead 提供无重名卡键列，cardKeys 还原姓名，fetchAll 经 Input.order 和 lookup_mem 保证重排后逐名查询成功。对任意 allow 只证明能建图。结合[既有结论](slot-rows.md)得到 Bridge 仍限 allowAll。

**未证**　仅凭 Valid 尚缺两项独立正式查询成功、名单无临时工？、Formal.values 成功且姓名恰为按原序过滤的普通名单。内部求值成功不能自动替代查询输出检查。未证明限制边的授权支持，未作独立复审。失败仍 unknown，U 按原串旁路，checked_safe 无剪枝能力。未签核 3.2 或 3.4，未启用。

## 实测

根目录 PowerShell，Lean 4.19.0，6caaee842e94。两份严格校验、构建和两份验收通过。

    .\openspec.cmd validate deduplicate-joint-rule-search --strict
    .\openspec.cmd validate implement-joint-rule-pruning --strict
    Set-Location lean
    lake -f protagonist.toml build Protagonist.SlotFields:olean
    lake -f protagonist.toml env lean audit/joint/reuse/SlotFieldsCheck.lean
    lake -f protagonist.toml env lean audit/joint/reuse/SlotRowsCheck.lean

[验收](SlotFieldsCheck.lean)对 19 项逐一检查类型和传递公理，仅 propext、Quot.sound，load 另有 Classical.choice。[样本](../../../tests/configs.json)及六个变体逐一通过 parse、allowAll 加载和 exactTest，两行五项与两根完整结果一致。九配置按文件顺序必填数为 3、2、2、4、5、5、6、7、6。FS.R5 用量 0、1、2 得 3、4、5 槽。BTX 与 BTX+ 各自 R8、R11 同面传谣人保留两源。[WM.R11](../../../../facts/data/rules/82a2aaf3c6d55784.json) 配情报商及第二主线 R1 得 5 槽。[LL.R9](../../../../facts/data/rules/d1135a0bcf0976ca.json) 无密钥时追加杀手得 4 槽。AHR 有三个成对面。

非法行另测。额外字段与末尾重复 m 不改变单查，首位布尔 m 遮蔽合法值，布局拒绝但槽读数可改变。缺 extra.b 或 x 为自然数时布局拒绝且槽查询失败，前插无关字段保持两根结果。以上不作合法制作或权限样本。Git 所有权限制使基线提交身份未独立核实，结果限本树。
