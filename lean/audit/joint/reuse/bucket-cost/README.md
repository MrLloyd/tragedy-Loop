# 单步分桶成本独立复验

本项对应[任务](../../../../../openspec/changes/deduplicate-joint-rule-search/tasks.md) 3.3、3.4、4.1、4.2 的分桶差量。**c1 A0 仍走完 7,217 次正式单步。查找、插入各判等 3,810 次，旧记录各 2,330,247 次。** 无发布或相对耗时结论。

## 复验方法

根目录 Windows x64、Python 3.12.10，重跑需 PATH 可用 Lean 4.19.0（6caaee842e94）、lake、leanc。第一条复查[脱敏证据](evidence.json)，第二条干净构建、串行采样并跑专项，输出至终端。

~~~powershell
python -B -X utf8 lean/audit/joint/reuse/bucket-cost/check_cost.py
python -B -X utf8 lean/audit/joint/reuse/bucket-cost/check_cost.py --run
~~~

[适配入口](check_cost.py)在 lean/.lake 独立子目录复制五目录源码和必要验收输入。按 lock.json 与 bench.CHANGES 核对 446 个 Lean 文件，唯一新差量 [StepReuse](../../../../Protagonist/StepReuse.lean) 锁 7755cbed…，lake -f protagonist.toml build protagonist 得 8edf66f5…，摘要与[实现验收](../bucket-check.md)一致。完整摘要在脚本及证据内。保留[旧检查](../edge-cost/audit.py)全部断言，旧记录按原锁核验，新候选独立绑定新锁。生成 C 不再有 reprLabel 和 lean_format_pretty，临时探针明确检查两者不存在，其余匹配数量保持。traceSHA256 含原森林计时，只标识当次诊断输出。未保存原始标签、状态或输入。

本次按上述入口的各步骤分段执行。干净构建 214 项、链接、采样、读票、负测、公理检查、离线核对及两提案本地严格校验退出码均为 0。规格命令为 .\openspec.cmd validate deduplicate-joint-rule-search --strict 和 .\openspec.cmd validate implement-joint-rule-pruning --strict。

## 控制请求与结果

同一 FS 明示三席授权，work=1。c0 打开后续算 13 次，c1 独立打开后以第二行去掉 temporary 正常追加。候选、计数、[原森林读票](../edge-cost/Tickets.lean)及[独立逐票检查](Receipts.lean)分别与 reference.json 全行字节一致。后者检查每个计划内完整键首见、全路径地址唯一、各票成功值或错误与依赖格一致、表大小及 more 后旧键、地址、未中标志的逆序后缀。旧记录仅可逐页比汇总，无法逐字节比较旧内部票。

|组与位置|正规化 请求 / 实调 / 命中|执行 请求 / 实调 / 命中|
|---|---:|---:|
|c0 P 0、3、6、9、12|20 / 20 / 0|20 / 20 / 0|
|c0 F 1、4、7、10、13|45 / 10 / 35|60 / 16 / 44|
|c0 U 2、5、8、11|0 / 0 / 0|0 / 0 / 0|
|c1 P0|4 / 4 / 0|4 / 4 / 0|
|c1 A0|729 / 729 / 0|6488 / 6488 / 0|

逐页对[原记录](../edge-cost/evidence.json)，A0 另对[复测](../edge-cost/repeat.json)及 c0、c1 原链事件。F1、4、10 各从 P0 取 4+4，F7、13 从 P3 取 4+4，F4、10 从 F1 和 F13 从 F7 各取 5+8。c0 原链重复 79/145，新计划内重复实调 0/66，U 分母为零仍推进。末表 base/delta/newest 为 0/66/145，saved 30。c1 从 0/8/8 重开至 0/7217/7217，旧项仅优先，consumed=1、turn=0，计划内重复实调 0/7217。未单列跨目标等键数。路径共 141993 帧，最长 20，atSlot 20193 次、尾长累计 279000、扩容 10 次均保持。原 forest 用唯一旧项、fast=true、新目标、预算 56，6488 步、5760 cuts、无错误，状态列与反转 saved 一致，均空。空列不能验证非空顺序或判无解。

|A0|同深组，大小×组数|旧完整散列|新完整散列|查找及写入各判等|
|---|---|---|---|---:|
|norm|1×9、720×1|1×9、720×1|1×729|258973 → 373|
|exec|1×8、720×1、5760×1|1×728、720×8|1×6488|2071274 → 3437|

同深按原串和日志长的散列分组，加入 point 仍不拆大组。各操作内实际 64 位散列已无同值对，映射到有限槽仍有碰撞。c0 两类各 30、36 个单键组，查找 / 插入判等反而从 133 / 34 到 145 / 38。判等统计进入 decEqKey，字段可短路。

## 时间与内存

下表独立于实调次数。无效请求预热后，墙钟从写入到整行返回，CPU 用 GetProcessTimes，峰值工作集含打开。存在并行负载，单轮不能推断时间收益。

|样本|墙钟 ms|CPU ms|峰值 B|
|---|---:|---:|---:|
|c0 候选合计|221.67|218.75|37998592|
|c0 计数合计|231.92|234.375|38010880|
|c1 A0 候选|29828.37|29125|99348480|
|c1 A0 计数|28839.06|28718.75|99311616|

独立原森林约 30314 ms。A0 堆图与两份旧记录逐项相同，去表后新增可达估算 46440218 B，其中执行答案 40670408、正规化 451493、键 277869、地址 4158440、其余 882008。按指针首次触及归属，未计空余容量等，不能视为独占或可释放字节。

## 分层与调用核查

依[架构](../../../../../docs/architecture/README.md)第 02、05、09 节与[核签](../../../../../docs/inverse/joint-reuse-buckets-signoff.md)，[原定义](../../../../../docs/inverse/solution-space.md)要求九配置同原串同成功历史，含静默尾、重复位置和零步。正向独占规则与投影。Q400 涉及同时结算，授权组序按 ADR-019 项目裁定。仅本人或明示三席完整列与有序组进入求解，未引入主持数据、UI 或决策器依赖。

- Main.c → Protocol.c 的 serve、request、handle。more 校版本沿用整表。新计划经 intake、start、installGrant 核对受众、许可、席序，空表起步。追加检查旧列和已录制前缀，仍保留全域轮转。临查返回旧记忆，失败整批恢复。内部 Scope false 无授权效力。
- Schedule.c 的 run → advance → one → workItem（5438、5124、4966 行）。priorItem 用旧原串、状态、当前 budget 0 与 consumed。其余 visit 经 Init.fetch、dispatch、rooted，提示取初始串和 budget 0，结构取快速森林与 budget a.cap，原串用 writing b.cap a.page 和 b.page 全森林。StepTraversal.c 四个 ask 调用点在 748、934、1219、1432 行，206 行进 request。first 与 allRows 使用 visit 回调，规格 search、forest 计数为零。
- norm 键含原串及全状态含日志，exec 另含完整 Normal 和标签。七构造按 0 至 6 混合，严格子树递归，参数列和完整事件序列从零左折。定位为 (0,w,日志长,B) 或 (1,w,日志长,B,point,L)，首项 Nat。Mode、many 种类与类型、null 类型只在定位略过。lookup 先 delta 后 base，四个 getCast 分支与插入 contains 均用派生完整判等，未中才进 original。StepReuse.c 1077、1091 行在 Round.program 的 normalize、execute 调用前计数。替换分支若触发则仪表中止。保留错误、终点空值与缺格的区别。
- [BucketCheck](../BucketCheck.lean) 的 fullKey 确认 LawfulBEq。Related 要同 Scope、两表逐键相等、逆序票列相等。step、observation、sequence_eq、restart 覆盖同序请求和提交恢复。afterScope、onceScope 结合 SessionCheck 成功批链约束逻辑未中，hint_eq、full_eq 至 run_strip 核对擦表结果。[Reindex](../Reindex.lean) 固定 Owner、完整键与 Cell.valid，量化任意两种 Hashable。cell 唯一，insert_iff、fold_iff 仅沿键等式输运，get_move、round_trip、writes 保持逐键查值。request_projection、hit_flag、stream、replay_projection 要求起表与 lookup 外延一致及同请求列。没有将旧布局直接供新定位读取。两专项有依赖根分别 22、10，传递公理仅 propext、Classical.choice、Quot.sound。
- BucketCheck、StepCheck、TraversalCheck 及补测覆盖同桶异模式、空值类型、集合种类、消息、控制、环境、换序、64 键扩容、错误重访、重复标签夹错误、右折票序与左序返回、静默尾和多来源。IntakeCheck、GrantCheck、SessionCheck、EdgeReview 和 15 行协议对独立 6 行覆盖越权、过期、临查、录制、重开、失败重试及 more。注入重复旧项时第二队位 31 票全中，故障及人工异键不主张自然可达。

固定请求列定理不独证自适应遍历、全部地址唯一、外部授权真实性或机器次数。仍依赖初始化、枚举、观察、投影忠实与工具链。未重跑 Projection、Fairness、36 组或全授权全历史对照，未签结整体提案、发布或启用。
