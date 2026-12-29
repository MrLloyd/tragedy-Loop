# 从合法制作到角色与获配读数

依据[核签](../../../../docs/inverse/joint-reuse-signoff.md)、[冻结表示](../../../../docs/inverse/joint-reuse-fixed.md)、[关系证明](../../../../docs/inverse/joint-reuse-relation-proof.md)、[复核](../../../../docs/inverse/joint-reuse-relation-check.md)和[绑定](../../../../docs/inverse/joint-reuse-relation-bindings.md)，补[槽桥接](slot-bridge.md)的读点。沿用[原始解空间](../../../../docs/inverse/solution-space.md)和 [F2](../../../../docs/math/foundation/config.md)。按[架构](../../../../docs/architecture/README.md)第 02、05、09 节及 ADR-002、006、007、017、019，[证明](../../../Protagonist/SlotValid.lean)仅导入 SlotBridge。对象是任意候选制作行，不读取主持端制作或他席消息，不改变单席、明示三席或选择组。正向规则、决策、适配、UI 和运行入口均未改。

## 已证链

1. parsed 用[正式 legal_iff](../../../Rules/Casting.lean)从同一 JSON 的 parse 成功取 decode 和 Valid。root 对已定位的公式双向展开 [query](../../../Calculus/Access.lean)，保留整库 check、输入和输出的有效性与类型。根用 schema、权限 0、未定参数 null textT 和受限快照。子调用沿[求值器](../../../Calculus/Eval.lean)的 locate 消耗余库，环境重新置为单位参数 true。
2. step 反演 firstProblem 的绑定和条件。若 present 为真，返回的诊断必须等于根的空值，与 present 矛盾。否则一元运算成功迫使诊断为某种 null，后续在实际扩展环境继续。skipChecks 消去范围、缺开关、缺附参、缺角色、缺来源、开关、日轮、选择、附参、日历。获配之后余库为角色定义加 assignment 和 catalog，角色之后只余后两库。passed 排除冲突分支返回 just，得到两个布尔测试为真。reads 复用整库检查，并对两次独立读取各验证输入、输出与余库，得到 [Formal.read](../../../Protagonist/SlotRelation.lean) 两项均为 ok (null problemT)。
3. distinctTest 先取 [castOK](../../../Rules/CastingConditions.lean) 的槽表绑定，再取 every 首项。nameEval 核对 F1.A 在内外库定位后的同一余库。rosterType 从受限字段成功反查原行成员，借 compatibleRow 的逐字段布局和有效性得到制作序列类型。nameFold 对真实折叠按行归纳，取首分量并向末尾追加卡键。cardRead 推出 F1.A 返回完整卡键列，compareNames 保留 [distinctSeq](../../../Rules/CastingExpr.lean) 的正式长度比较。去重列是排序列的子列，等长故相等，逆排列与卡键映射得到完整名单无重名。该结论不依赖加载成功。
4. loadNames 从任意 allow 的成功加载取同一次名单读取及逐键解码。distinct 用返回值唯一性和映射还原得到 [Distinct](../../../Protagonist/SlotBridge.lean)，parsed 再由 distinct_cards 得普通过滤后仍无重复。未声称任意限制能保留支持。
5. allocation 用 allocation_shape 定位实际左右式，反演守卫与两个 mask。masks 从正式整袋相等取同一元素类型，保留各自的原集合种类、原列与比较。右侧绑定值经 F2.槽 的相同余库接回角色测试。左侧仍在获配余库内执行。

## 复验及边界

根目录 PowerShell，使用 PATH 中 Lean 4.19.0。

    .\openspec.cmd validate deduplicate-joint-rule-search --strict
    .\openspec.cmd validate implement-joint-rule-pruning --strict
    Set-Location lean
    lake -f protagonist.toml build Protagonist.SlotValid:olean
    lake -f protagonist.toml env lean audit/joint/reuse/SlotValidCheck.lean

两项严格校验、构建和[验收](SlotValidCheck.lean)通过。23 条定理逐项 #check 和 #print axioms。found 仅 propext，loadNames、distinct、parsed 使用 propext、Classical.choice、Quot.sound，其余仅 propext、Quot.sound。Git 所有权检查阻止独立确认 a8767b6，未改配置，结果限本树。

[九配置](../../../tests/configs.json)重序列化后加首尾空白，普通槽数与必填数分别为 FS 4/3、BTX 3/2、BTX+ 3/2、MZ 4/4、MC 5/5、HSA 5/5、WM 6/6、AHR 7/7、LL 6/6。沿用[已有变体](SlotBridgeCheck.lean)的输入，核对完整根、独立诊断、原名单顺序、去重和成功加载读数。

- FS 重名与临时工？均获配通过而角色失败，仅重名的去重为假。临时工加局外人及复制它的模仿犯通过，普通槽不变。平民带来源获配失败。
- BTX 两项传谣人贡献见 [R8](../../../../facts/data/rules/081aa327f8b5d970.json)与 [R11](../../../../facts/data/rules/5dfad689bca7fed4.json)。省写、正序、逆序同得 R11、R8 各一，重复 R8 或多一份 R11 失败。MC 省写歧义时缺来源先报、角色与获配单查通过，错配来源时获配失败，交换同面卡保留各自来源。
- 样本中左列与前插库 readRows 相同。全称仍需证明前插库对应、两列具体序列类型及有效性、Formal.values 过滤解码与左列一致、字段行库存对应和加载总成功。尚不能从 Valid 得到 Evidence 或完整 Bridge。[联合表](joint-relation-check.md)仍保守，checked_safe 不提供剪枝能力。未签核整体 3.2、3.4，未启用优化。
