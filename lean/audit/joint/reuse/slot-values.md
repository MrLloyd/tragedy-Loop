# 合法制作的普通获配与加载

[证明](../../../Protagonist/SlotValues.lean)与[逐根检查](SlotValuesCheck.lean)补齐 [SlotReads.load](slot-reads.md) 的 remaining。只涉及[去重任务](../../../../openspec/changes/deduplicate-joint-rule-search/tasks.md) 3.2、3.4 的制作表示分项。沿用[联合核签](../../../../docs/inverse/joint-reuse-signoff.md)、[固定表示](../../../../docs/inverse/joint-reuse-fixed.md)、[关系证明](../../../../docs/inverse/joint-reuse-relation-proof.md)、[复核](../../../../docs/inverse/joint-reuse-relation-check.md)和[绑定](../../../../docs/inverse/joint-reuse-relation-bindings.md)。

## 同一行的三项条件

1. [F1、F2](../../../../docs/math/foundation/config.md)区分制作名单与衍生实体。[临时工？](../../../../facts/data/characters/65616fb9bc763887.json)禁止制作。由[守卫反演](slot-valid.md)的 checks 取角色真值。excluded 进入槽表绑定，排除去重失败的短路分支，取第二个条件。nameEval 在同一受限视图定位 F1.A，根查询与内调用都在 catalog.drop 2 和新单位环境求值。对卡键列表的成员否定即姓名列不含临时工？。cardRead 独立给出该列存在且无重复。
2. [Formal.values](../../../Protagonist/SlotRelation.lean)在原库前加普通获配。checked 由原库检查和新增头部的实际检查计算得到整库通过。定位后余库恰为 library。SlotReads.readable 从兼容行给出主体 0 当前视图可读，check_sound 与 [library_total](../../../Space/SafetyEval.lean)用单位真值给出成功、有效且良型的结果。root 恢复同一次 query。decode 在有效序列上逐项用[字段解码](slot-fields.md)的 decodeSlot，姓名不变，label 的非键兜底在有效对上不可达。
3. 两个 fold 读同一 now.roster，不受余库或局部绑定差异影响。rosterType 保证每项首分量为卡键。oneCard 展开[普通条件](../../../Rules/CastingExpr.lean)与分配卡、累计.分配卡、槽表、单位绑定。先读当前卡首分量，局外人和模仿犯追加空列，其余追加同名一项。sync 从空列起，每次制作卡追加一个名字，普通获配按上述分支追加，利用 filter 对拼接的分配律保持前缀等式。values 用 F1.A 实际返回值唯一性恢复同一 ns，得到 ps.map Prod.fst = ns.filter Make.ordinary，逐位置保留顺序和重数。
4. load 将上述结果交给 SlotReads.load。已有库存和[字段证明](slot-fields.md)核对原行槽表，过滤后无重名，排序只改变取回次序，fetchAll 可按姓名逐个查回。未假设加载成功。结合 [SlotRows](slot-rows.md) 可继续核对非空槽投影，整袋比较不承担姓名顺序证明。

## 边界及反例

[获配表达式](../../../Rules/CastingConditions.lean)取整对面，标准单面平民用空来源，有背面仍占同一张卡。原 source 对显式来源取袋，省写时取候选首项或空袋，歧义另由缺来源检查拒绝。局外人另查单面、目录、自带排除及 BTX+ 因果残片限制，模仿犯另查复制，过滤不豁免这些守卫。LL 追加与自带身份仍按原库存分开。

[原串入口](../../../Protagonist/SlotRelation.lean) fromRaw 先解析并查获配，再加载。FS 第四卡改男学生、MC 第三卡清空来源均能加载但完整制作拒绝，说明不能逆推合法性。FS 第四卡改临时工？仍可读 values，但加载与完整制作都拒绝。九个合法样本使用全拒绝 allow 时均加载成功而 permits 为假。域为空也能排序并按名查回，故[桥接](slot-bridge.md)的许可条件仍须单证。

[调度](../../../Protagonist/Schedule.lean)从 rankedSeed 经 prepare、assemble 生成，未调用新增定理。合法原行结论不覆盖任意枚举结构。[restrictSlots](../../../Protagonist/Propagation.lean)在有增密线索时对 FS.R3 与单项 FS.R6 的主谋域限制仍需同授权历史支持证明。checked_safe 恒通过，未证保留 unknown，U 全域旁路。按[架构](../../../../docs/architecture/README.md)第 02、05、09 节，证明只依赖既有联合模块及正式模型，未改正向语义、单席或明示三席观察、选择组、UI、热路径和发布。无独立交叉复审、性能、整组验收或剪枝启用结论。

## 本树复验

根目录 PowerShell，PATH 中 Lean 4.19.0，6caaee842e94。两项严格校验、构建与六份检查均通过。

    .\openspec.cmd validate deduplicate-joint-rule-search --strict
    .\openspec.cmd validate implement-joint-rule-pruning --strict
    $env:LEAN_NUM_THREADS='2'
    Push-Location lean
    try {
      lake -f protagonist.toml build Protagonist.SlotValues:olean
      if ($LASTEXITCODE) { throw "构建失败" }
      foreach ($n in 'SlotReads','SlotValid','SlotBridge','SlotRows','SlotFields','SlotValues') {
        lake -f protagonist.toml env lean "audit/joint/reuse/${n}Check.lean"
        if ($LASTEXITCODE) { throw $n }
      }
    } finally { Pop-Location }

[新检查](SlotValuesCheck.lean)和[原检查](SlotReadsCheck.lean)逐根输出全称类型及传递公理。新 excluded、oneCard、sync、decode、checked、values 和原 granted、readable、total、stock、givenRead、columns、inventory、loaded 各仅 propext、Quot.sound。两份 load 各另有 Classical.choice。

|模组|槽|自带身份|普通名单|
|---|---:|---:|---:|
|FS|3|3|4|
|BTX|2|2|3|
|BTX+|2|2|3|
|MZ|4|4|4|
|MC|5|5|5|
|HSA|5|5|5|
|WM|6|6|6|
|AHR|7|10|7|
|LL|6|6|6|

新检查直接按输入名单逐项对比，另验全允 exactTest、FS 临时工及复制局外人、MC 同面异源换位和 AHR 三个背面。既有检查复跑 BTX 双源省写、正逆序、重复和多余来源，BTX+ 覆盖前平民及缺字段等变体。有限样本只作回归。
