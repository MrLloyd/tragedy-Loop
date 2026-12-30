# 同史主谋许可的配额归约

承接[制作槽复核](joint-reuse-master-review.md)。仅审查[去重任务](../../openspec/changes/deduplicate-joint-rule-search/tasks.md)中 FS 主谋的一个前提。[Lean 证明](../../lean/audit/joint/reuse/slot-quota/Quota.lean)给出条件充分性及反向反例。**所有可达历史是否都满足逐步条件仍未证明。** 不签结或启用。

## 范围和依赖

按[原始解空间](solution-space.md)固定合法 Unicode 原串 w、解码制作 r、同一条有限成功整步路径及授权查询 q。包括零步、静默尾和重复消息。应用时须核实 intake 受理，单席或明示联合三席，初见 agrees、末点 exactView 的消息列和选择组共同相等。证明只用 exactView 的首列消息等式，不能倒推初见、权限或可达性。[架构第 02、05、09 节](../architecture/README.md)及 ADR-002、006、007、017、019 决定依赖方向。制作、隐藏控制点与账本只用于验收证人。ADR-005、008、009、018 的分席、界面和决策权限不变。未修改正式正向、求解器或发布记录。

事实按 [FS.R3](../../facts/data/rules/4ccfefbd4e7a33e6.json)、[FS.R6](../../facts/data/rules/8ff617a0561ece90.json)和 [FS 主谋](../../facts/data/identities/c6319a0ee0d7bd24.json)。主谋能在⑤给同区角色或所在版图放一密。流言可给任一版图放一密，每轮限一次。网络只描述候选来源，不能把与盘差相容的来源当作实际发动者。

## 独立推导

记 P 为 q.seed.board 姓名追加神灵、转校生后去重，G 为 [gainsOf q](../../lean/Protagonist/Propagation.lean)。只在首列、FS、首盘姓名白名单及无友好声明时取 consume 折叠，其余取空。对指定姓名 x，按出现顺序取所有 x 不在 here 的线索轮号串 M。比较轮号原串，不按地区分账。Limit 等价于 M 无重复（nodup_iff），位置不同而值相等仍分别计数。

1. decimal 以十进制左折叠反解 Nat.toDigitsCore。燃料大于输入时，先还原商再读余数，任意后缀均保持。故 unique 可消去相同前缀和数字表示，apart 用首字符排除主谋键冲突。assign 在主谋键取 x，来源键按 zipIdx 检索对应 here。atKey 用同下标的 getElem? 单值性排除借用别处同区行。
2. 固定 x，Fits 表示各来源选一值且同轮禁止双流言。两处缺席就都被迫流言。反向把所有在场处设为同区，其余设为流言即可。fits_iff 只描述这个等价，另需 x ∈ P 才有主谋初域值。retain 将规范值交给[原见证证明](../../lean/audit/joint/reuse/slot-review/Witness.lean)的 inferred，经 network_eq 和 propagate_iff 得到真实终域成员。即使在场时实际使用流言，也不必还原实际来源。
3. counter 在 network [医生,护士] 上用内核归约检查两条相同的轮 1 学校线索，here 均仅护士。医生仍在 propagate 终域，固定医生却无 Fits。每个来源表能以医生配流言支持医生，又以护士配同区支持同区，配额表可分别用另一端的同区支持两端流言。旧文的甲乙反例成立。[合成查询](../../lean/audit/joint/reuse/slot-quota/Checks.lean)另走真实 gainsOf、inference 和 restrictSlots，名单还含两位延迟角色。重复报数是构造数据，未主张可达。两个空区会删空，单空区加护士区只剩护士，跨轮双空区保留两人。
4. [旧复核](../../lean/audit/joint/reuse/slot-review/Review.lean)的 atom_iff 刻画多值域逐表支持，不能把 Models 读成单值赋值。exactQuota 只用充分方向接 [master_iff](../../lean/Protagonist/SlotSupport.lean)。非空 G、Y 恰为 FS.R3、X 恰为单项 FS.R6 时才对原序每个正面主谋提出条件。sameRaw 用同一 cfg 解析、加载、取值，借 criterion 的袋排列恢复净库存，再由原配许可得到 checked 固定、两种收缩各自的地址及 formal_pause 的行保持。它不构造调度块，不保证已访问地址，更不证明原串旁路可替代结构页。

## 整步归纳

Trace 从 [beginGame](../../lean/Rules/Flow.lean) 起步，initial 从成功初始化推出空线索。每边要求 [Machine.step](../../lean/Calculus/Machine.lean) 成功，protocolEdge 将 [takeStep](../../lean/Rules/Protocol.lean) 的成功边归入其中。以真实状态的 loop 字段读取 n → k，要求 n ≤ k。令 C(s) 是 [visible](../../lean/Protagonist/Observation.lean) 全列从空 Seen 折叠 consume 的结果中的 gains。它尚未套用白名单和友好声明守卫，因此可在末点统一关闭。

- growth 由 visible_step 及 appendFold 对 consume 的消息归纳证明 C(t) = C(s) ++ Δ，Δ 按旧长度 drop 得到，保留所有顺序与重数。每步另查 Δ 中的缺席轮号串为空，或恰为 [十进制 n] 且本步为真实提交。允许任意多同区项和提交无可见变化。每个缺席位置按新增它的整步归属，每步至多接收一个，故不同位置对应不同提交。跨轮边按旧轮收费。
- charge 读取运行帧“任意提交”和 pendingAct 的 FS.R6、密。booked 在 actDone 中查同一对，忽略日与阶段，与[轮内计数](../../lean/Rules/Power.lean)的筛选字段一致。提交前要求未登记。waiting 用“任意完成”和同一待登记标记，separate 证明等待与提交不能同帧。对照[点 108 与 111](../../lean/Rules/Acts.lean)，点 108 提交后不能立即假定登记已完成。
- 辅助位初始假，同轮按旧值或 charge 更新，严格换轮清零。每个出边的旧位为真时必须能查到 booked 或 waiting。它只记录提交，与线索无关。由互斥及未登记推出提交时旧位必假。换轮与[复原清空](../../lean/Rules/Round.lean)可不同步，不要求新轮立即看到空表。
- account 归纳保持 M 无重复，且每个旧元素来自更早轮，或来自当前轮且占用位真。空增量由轮号单调和占用保持传递。单个缺席项只能来自未占用的旧轮，按十进制单射排除与更早轮冲突。fromTrace 取 exactView 第零列，守卫开启即应用归纳结果，关闭时空串自然满足。无需调用者另交整史次数界。

## 仍需正向证明

首盘白名单的 all 可在空表上为真，需从复原发布与延迟登场证明名单覆盖。consume 看旧 phase、cycle、live，并把可解析的版图密数字赋值都算作线索，未比较新旧大小。须证明所有适用步的发布同步、旧位置和死亡更新、无重复或下降误报，以及排除代用能力、额外原点等异区来源。还须证明时钟、提交前检查、待登记与登记保持在所有合法边上成立，特别是中断、死时分支和轮末。waiting 只认可普通完成帧，若合法流言可经过其他中间帧，需另证或细化该条件。条件失败不构成误删证据。

## 本地复算结果

从根目录运行 `python -B -X utf8 lean/audit/joint/reuse/slot-quota/verify.py`。加 `--quick` 跳过长重放。[复算脚本](../../lean/audit/joint/reuse/slot-quota/verify.py)使用 PATH 中 Lean 4.19.0、两线程、仅构建 Protagonist.SlotSupport:olean 和本次验收依赖。逐项 #check 和 #print axioms 覆盖 37 个新显式声明及 4 个既有根，传递公理限 propext、Classical.choice、Quot.sound。未复建发布程序。[联合清单](../../lean/audit/joint/release.json)与[正向清单](../../lean/audit/algebra/release.json)指向同一正向摘要 931c8fd1c8…，不代表本轮重验了发布物。

[逐点测试](../../lean/audit/joint/reuse/slot-quota/Replay.lean)读[原夹具](../../lean/audit/joint/fixtures/)制作和标签，重新投影，不读保存的 views。延迟两例用 cross 的第 4 卡替换姓名、初区和对应登场选项，取前 37 步。每条路径含初始化，各停点独立检查 0、1、2 和明示联合。受理后比对 agrees、exactView 和同串 fromRaw 原配，非空 G 再查名单、域和规范来源。最终等待帧条件在单独的逐步重放中补验，脚本已合并两项。

|路径|主谋|步数|受理视图 / 总数|流言提交|末点原始 C 长度|
|---|---|---:|---:|---:|---:|
|same|大小姐|92|360 / 372|1|2|
|spent|大小姐|90|352 / 364|1|1|
|cross|职员|161|636 / 648|2|2|
|miss|大小姐|82|320 / 332|1|2|
|alternate|大人物|92|360 / 372|1|2|
|神灵|神灵|37|140 / 152|1|1|
|转校生|转校生|37|140 / 152|1|1|

共 591 步、598 个停点、2392 个视图。84 个 outside 不计作受理，2308 个受理均保留原配。alternate 的原始 C 有两条，首盘白名单关闭提取，不以它检验异区来源。其余六条路径核查三席各自的原始增量，联合首列复用席 0 的同一事实。样例未见真实误删，不能代替全称证明。
