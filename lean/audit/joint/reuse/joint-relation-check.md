# 固定层内观察与制作槽的同史核验

本项限 3.2、3.4 的两张表。按[核签](../../../../docs/inverse/joint-reuse-signoff.md)、[冻结表示](../../../../docs/inverse/joint-reuse-fixed.md)、[关系证明](../../../../docs/inverse/joint-reuse-relation-proof.md)、[独立检查](../../../../docs/inverse/joint-reuse-relation-check.md)和[读点绑定](../../../../docs/inverse/joint-reuse-relation-bindings.md)核对。以[原始定义](../../../../docs/inverse/solution-space.md)的有限原串与整步标签史为对象。Git 所有权检查阻止核对 efdae93，结果限本树实际文件。

## 构造与不变量

[实现](../../../Protagonist/JointRelation.lean)只导入 SlotBridge，依赖方向为求解器到正式正向。未改正向数学层、求解语义、协议、调度或发布。依据架构 02、05、09 和 ADR-002、006、007、017、019，授权只取已受理的单席或明示三席 Query。ADR-005、008、009、018 所涉主持数据、适配、界面和决策均不参与。资料索引不进入计算。

- prepare 限同一来源模式、层号、余深和目标。用 [ObservationLayer](../../../Protagonist/ObservationLayer.lean) 清掉调用方缓存，已知位置重新解析、初始化、重放。未读或守卫不明传 false。A 用整个标签列的前 k 项，要求 k ≤ 全长 ≤ k+d，其他模式 k 为零。split_run、reverse 由成功全史取同根旧状态和至多 d 步的后缀。地址顺序、旧记录确属该前缀、版本与授权隔离仍需上游证明。建层失败不得解释为无解。
- position 和 aligned_indices 由同一列 map 得到槽位置。槽只用来源、地址和原串，标签仍由原位置保存。重复位置用层内下标区分。两表的 S 定义相同，E 取同一字典积的同一个元素。joined 在观察行后只加 C 私有列。outsideO、outsideC 分开 P、C，total 证明列名无重复。初域拼接两表未筛选原子，重复原子仍计入队列预算。
- witness 直接给两个真实成员行及其对联合赋值的支持。restored 从任意建表断点恢复有序两表。scan 保持冻结快照与提交后支持。paused、true_pause 保证两段有限出队保持真行，complete 在两段之和等于预算时恢复同一分支和空队列。预算为初域长度加一再乘二。均复用[传播定义](../../../Protagonist/Propagation.lean)。
- projection 与 stable_row 限本两表、合法位置和给定积元素。稳定 S 反查两表各自的 unique_tag，强制同一位置。两表接受与 E 无关且补齐全积，故可重新取同一个 E。不能推广到任意依赖 E 的第三表。exact_item 仅在已读且同串解析、Round.program 初始化、整史重放成功时等价于 query.agrees 和 exactView。edge 对任意切出的成功边保留两端 fits。未知行存活不证明成功，空块不代表全域空。

## 制作边界

[槽表](../../../Protagonist/SlotRelation.lean)的 checked 只在 fromRaw 成功且 Bridge 实际成立时给定值，其他情形留未知。fixed 反查同串、Bridge 和 Matching.Valid，checked_fixed 给条件反向。kept 通过 checked_safe 证明这里没有槽删值。U 即使能加载也旁路，观察仍核验。沿用[槽桥接缺口](slot-bridge.md)，不能由 Casting.Valid 推出 Formal.load 成功、去重和获配读数对应，也未证明受限 FS 推断适用。本项仅用 allowAll。未验证完整调度、全域覆盖、性能或入口实参，不授权启用。

## 复验

根目录 PowerShell，PATH 中使用 Lean 4.19.0。

    .\openspec.cmd validate deduplicate-joint-rule-search --strict
    .\openspec.cmd validate implement-joint-rule-pruning --strict
    Push-Location lean
    try {
      lake -f protagonist.toml build Protagonist.JointRelation:olean
      if ($LASTEXITCODE) { throw "构建失败" }
      lake -f protagonist.toml env lean audit/joint/reuse/JointRelationCheck.lean
      if ($LASTEXITCODE) { throw "复验失败" }
    } finally { Pop-Location }

[验收](JointRelationCheck.lean)使用[正式记录](../choice-events.jsonl)第 1、85 行。制作重序列化并加首尾空格。MZ 单席 0 的 4、5 步与 LL 明示联合的 5、6 步分别同观，保留静默尾和重复项。零步失配，清除伪缓存后未读与坏串留未知。检查重排、A 余深 1 和 0、非法基长、跨模式、重复列、空字典、U 旁路和两表交界断点。错位负测只在验收注入空名单却有一个必填槽的图，观察仅位置 1 支持，槽仅位置 0 支持，联合两位置均消失。它不代表正式 checked 能拒绝。25 项定理逐条检查类型和传递公理，仅见 propext、Classical.choice、Quot.sound。
