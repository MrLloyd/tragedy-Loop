# 获配左右列与普通名单

按[架构](../../../../docs/architecture/README.md)第 02、05、09 节及 ADR-002、006、007、017、019，本项仅在[核签](../../../../docs/inverse/joint-reuse-signoff.md)的[固定表示](../../../../docs/inverse/joint-reuse-fixed.md)下补[合法制作](slot-valid.md)到[槽桥接](slot-bridge.md)的条件证明。[源码](../../../Protagonist/SlotRows.lean)只导入 SlotValid。输入为候选行，沿用 [F2](../../../../docs/math/foundation/config.md) 的整面和来源袋，未增加主持资料、他席消息或其他权限。单席与明示三席的历史匹配不变。正向模型、决策、界面、适配和执行入口均未修改。

## 从实际调用取证

1. [SlotValid.allocation](../../../Protagonist/SlotValid.lean) 从 Valid 反演同一获配守卫和两个 mask。same 按表达式归纳，在任意环境中要求每个直接引用的 locate 结果连余库相等。left 核对唯一引用 F2.槽。前插左列后根余库为 library，原获配余库为 castDef :: deps。两者均到 stockDef 和 assignment.drop 4 ++ catalog。extraCheck 复用原库检查并归约新增项。right 用 [query](../../../Calculus/Access.lean) 的双向展开核对权限 0、同一 restrict 快照、true 单位参数和输出检查。内部 call 重建 unitRow，外层绑定不泄入。
2. appendStep、sequence、shape 对成功折叠的累积列归纳。raw 只需 Valid，得到左列为 slotT 序列、右列元素类型为 slotT 及原整袋比较。columns 另从同一行 allowAll 成功加载的 load_data 取右读数，由求值唯一性确定右列种类、有效性。transfer 用两次排序排列把完整 V 的有效性传回左列，遂通过前插查询的输出检查。两边各自与对应读数逐项相等，左右之间只推出排列。
3. scope 按最近绑定证明自由变量 lookup 一致时求值相同。independent 核对左项只读分配卡、槽表。item 反演普通获配的真实条件及面比较，非普通不输出，标准平民对应空来源，其余复用同一次 source 结果。push、together 沿名单同步追加，ordered 从 Formal.values 取根的有效序列与解码。emptySlot 由类型、背面和来源映射长度排除其他值解为标准平民。decoded 逐项保留同一个 Make.slot 的结果，来源不重排、不去重，成对面不拆。
4. evidence 与 loaded 合成 [Bridge](../../../Protagonist/SlotBridge.lean)。acceptedRaw 用 [formal_iff](../../../Protagonist/SlotRelation.lean) 从同一原串取 Valid 与加载成功，故 allowAll 成功时 checked 返回该固定项且 exactTest 为真。失败留未知。[联合表](joint-relation-check.md)的 checked_safe 仍无剪枝能力。

## 复验

根目录 PowerShell，PATH 使用 Lean 4.19.0。两项规格严格校验、构建和两份验收均通过。

    .\openspec.cmd validate deduplicate-joint-rule-search --strict
    .\openspec.cmd validate implement-joint-rule-pruning --strict
    Set-Location lean
    lake -f protagonist.toml build Protagonist.SlotRows:olean
    lake -f protagonist.toml env lean audit/joint/reuse/SlotRowsCheck.lean
    lake -f protagonist.toml env lean audit/joint/reuse/SlotValidCheck.lean

[本项验收](SlotRowsCheck.lean)逐条检查 21 项类型和传递公理。均用 propext、Quot.sound，columns、evidence、loaded、acceptedRaw 另用 Classical.choice。对[正式输入](../../../tests/configs.json)比较两次内部求值、两次正式读取、类型、有效性、整袋、过滤解码、库存与精确测试。普通数/必填数为 FS 4/3、BTX 3/2、BTX+ 3/2、MZ 4/4、MC 5/5、HSA 5/5、WM 6/6、AHR 7/7、LL 6/6。另用 B、A、B 检查解码保序保重，此项不作合法制作。

[变体复验](SlotValidCheck.lean)覆盖 FS 临时工、局外人与模仿犯、重名、临时工？及平民带来源，BTX 两条传谣人贡献省写、正逆序及重复和多余来源，MC 同面换位、歧义和错误来源，AHR 三项成对面及 BTX+ 覆盖前平民。BTX 贡献核对 [R8](../../../../facts/data/rules/081aa327f8b5d970.json)与 [R11](../../../../facts/data/rules/5dfad689bca7fed4.json)。样本不承担全称证明。

尚未证明任意合法行加载总成功、fieldRow 库存对应或受限槽的授权支持。未派代理，未做独立交叉复审。Git 所有权检查阻止独立确认 1504318，结果限本树。未签核 3.2、3.4 整组或启用优化。
