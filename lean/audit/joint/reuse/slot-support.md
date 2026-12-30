# 同一合法原串的制作槽支持

基线 5963a42。[证明](../../../Protagonist/SlotSupport.lean)只导入 SlotValues。[检查](SlotSupportCheck.lean)独立运行。依据[原始解空间](../../../../docs/inverse/solution-space.md)、[联合核签](../../../../docs/inverse/joint-reuse-signoff.md)和[固定表示](../../../../docs/inverse/joint-reuse-fixed.md)，仅覆盖[去重任务](../../../../openspec/changes/deduplicate-joint-rule-search/tasks.md) 3.2、3.4 的制作槽分项。单席或明示三席仍按同一条完整历史比较初见、逐席消息和选择组。原串是候选证人，不向求解器提供主持端制作。

## 从合法性到地址

1. raw 对同一 w、j、r 只需 Json.parse、Casting.decode 成功及 Casting.Valid。用[守卫反演](slot-valid.md) reads 的第二项取得 F2.获配 的空诊断，用[合法行加载](slot-values.md) load 得到任意 allow 下的实际结果。将这两项送回 [formal_iff](../../../Protagonist/SlotRelation.lean)，没有额外读取或加载假设。
2. allSlots 用[行证明](slot-rows.md) acceptedRaw 固定 checked 并确认 exactTest，necessary 给出 possible。address 对每个 shrink 返回有界下标，实际 get 取回同一 xs。地址不具跨模式唯一性。图 [[0,1],[0]] 和库存 [0,1] 的解 [1,0] 在关闭收缩时地址为 1，开启后为 0。块中相同路径也能占多个位置。未断言固定图和开关下有重复下标，[匹配器](../../../Protagonist/Matching.lean)会去重当前选项。
3. 已知路径下标取回 p、原串一致、有效选择等于 checked、外部赋值在乘积内时，loaded 给出 Bridge，formal_pause 保证任意建表预算 n、泵送 x、恢复 y 后整行仍在域内。noGains 以实际 gainsOf 为空改写 restrictSlots。均不产生未定位的路径或外部格，不保证[调度](../../../Protagonist/Schedule.lean)从 rankedSeed、prepare、assemble 枚举出的任意结构与此图一致。

## 许可的充要条件

dataOf 展开实际 Formal.load。paired 用合法名单无重名和 lookup_mem 将每个姓名映到原槽，再将整个配对映到排序置换两侧。因而有一列 qs 是原序 Formal.values 返回的 ps 的排列，其两列分别正是排序姓名和加载结果。来源重数、背面和姓名一起移动。

criterion 从全允加载取同一行的 Evidence，以 Formal.values 和 F2.槽 的单值性对齐受限加载。由[桥接](slot-bridge.md) compared 和配对置换，剔除标准平民后与库存等袋。长度由置换给出，库存无标准平民由过滤成员给出。bag_iff 仅剩 permits，permitsPairs 逐项展开后沿置换双向搬回原列。original 合并上述存在性与充要条件，允许全拒绝。

master_iff 展开[实际限制](../../../Protagonist/Propagation.lean)。仅在增密线索非空、[主线 FS.R3](../../../../facts/data/rules/4ccfefbd4e7a33e6.json) 且副线恰为单项 [FS.R6](../../../../facts/data/rules/8ff617a0561ece90.json) 时，要求原列每个正面主谋的姓名在 inference 域中有对应主谋原子。此处只刻画函数。尚未证明同授权相容历史必保留该原子。checked_safe 仍恒通过，失败或证据不足保留 unknown，U 全域旁路。未改入口、正向、协议、UI、热路径和发布，无新增剪枝或独立整体验收结论。

## 复验

根目录 PowerShell，Lean 4.19.0。两项严格校验和以下构建、八份检查通过。

    .\openspec.cmd validate deduplicate-joint-rule-search --strict
    .\openspec.cmd validate implement-joint-rule-pruning --strict
    $env:LEAN_NUM_THREADS='2'
    Push-Location lean
    try {
      lake -f protagonist.toml build Protagonist.SlotSupport:olean
      if ($LASTEXITCODE) { throw "构建失败" }
      foreach ($n in 'Slot','SlotBridge','SlotValid','SlotRows','SlotFields','SlotReads','SlotValues','SlotSupport') {
        lake -f protagonist.toml env lean "audit/joint/reuse/${n}Check.lean"
        if ($LASTEXITCODE) { throw $n }
      }
    } finally { Pop-Location }

逐根查看全称类型与传递公理。paired、permitsPairs 仅依赖 propext、Quot.sound。raw、allSlots、noGains、dataOf、criterion、master_iff、original 另依赖 Classical.choice。

[九配置](../../../tests/configs.json)全允固定，全拒绝仍加载且 exactTest 假、checked 未知。FS 仅限职员取主谋使其排到首位，配对和净袋均保持，两种开关均找到地址。另以合法 FS.R3 配 FS.R6 制作，交叉切换合成查询的增密和职员在册状态。仅增密且缺职员原子时精确检查失败，仍保留未知。这是加载不能推出许可的反例，合成查询不证明同史误剪。既有检查覆盖畸形行、重名、临时工？、BTX 双源省写及重复、MC 歧义与错源、成对面和旁路。有限回归不能代替全称证明。
