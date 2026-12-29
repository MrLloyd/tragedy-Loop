# 单步表分桶隔离验收

2026-12-30，Windows x64，Lean 4.19.0（6caaee842e94）。仅对应[核签](../../../../docs/inverse/joint-reuse-buckets-signoff.md)许可的 3.3、3.4 分桶差量。未启用。

## 构建与边界

按[架构](../../../../docs/architecture/README.md)第 02、05、09 节及 ADR-002、005、006、007、008、009、017、018、019 核对。[原始解空间](../../../../docs/inverse/solution-space.md)仍按同一原串同一成功历史匹配单席或明示三席的初见、消息列和有序选择组。包括零步、重复和静默后继。九配置的合法性和消息由正式正向定义。分桶只读既有候选，未增加观察、规则、删值或 UI 和决策器依赖。

在 lean/.lake/bucketTmp 复制五个源码目录、protagonist.toml 和 lake-manifest.json，以 lake --no-cache -f protagonist.toml build protagonist 干净构建，214 项成功。按 lock.json 及 edge-bench/bench.py 的 CHANGES 比较五目录锁定的 446 个 Lean 文件，副本与原树相同，仅 [StepReuse](../../../Protagonist/StepReuse.lean) 偏离旧锁。内存换回旧定位块后恢复原 SHA256。候选 SHA256 如下。

|文件|SHA256|
|---|---|
|StepReuse.lean|7755cbed831d9ca60fa23eff61f379bec306e56b3c2d4fee325396c9d9b430b1|
|protagonist.exe|8edf66f5b7131a7595deb9fecb9d89b143eb376ecbfaf76179f8aafde56997f7|

## 全称结论与前提

[BucketCheck](BucketCheck.lean) 在本次实例上核验完整 Key 的 LawfulBEq 和 fullKey。值与列表按严格子结构互递归，列表累积量从零左折。七构造按 0 至 6 起算，键类别先于键串，左子先于右子。日志逐事件折入参数列，执行再取当前参数列。首项 Nat，余项依次为原串、日志长度、日志量，执行另加节点号与参数量。模式、many 种类及类型、null 类型仅在定位时略过。完整状态、日志、Normal、标签及操作仍按原结构判等。

固定相同 Scope，Related 要求 base、delta 分别逐键相等且 newest 全等。step 对真实 request 分命中与未中，get?_insert 只沿完整键等式输运依赖值。observation 用 afterScope 得答值、miss 与任意后继查询相等。sequence_eq 对任意有限同序地址与键列归纳，故每个前缀都保留完整逆序票列。restart 用 committedScope 保证同所有者恢复后仍关联，resumedScope 保留查询，丢弃时由 base 条件直接得到逐键相等。

这些定理比较当前实例下的关联试算。跨定位函数的外延还原依据[分桶证明](../../../../docs/inverse/joint-reuse-buckets.md)与[独立复核](../../../../docs/inverse/joint-reuse-buckets-check.md)，依赖空表、插入和枚举引理及 Cell 唯一性。没有把旧桶交给新实例，也未在 Lean 同时实例化两种布局。固定请求列定理本身不证明自适应遍历产生同一列。

## 从入口核对调用

- [Main](../../../Protagonist/Main.lean) 的 main 调 [serve](../../../Protagonist/Protocol.lean)，逐行 request、handle。受理和 start 成功时，合并 IntakeCheck、SessionCheck 在内存复证 accepted_install。installGrant 检查受众、许可和席序，建立空私表。more 保留同版本试算，追加实查仅以旧 saved 优先并重开全域。临查、失败保留旧记忆，录制不换目标。
- [Schedule](../../../Protagonist/Schedule.lean) 的 run、advance、one、workItem 先取 prior，使用原写法、旧态、budget 0 和 consumed。其余按 turn 取提示 initial、结构层或对角原串。visit 经 Init.fetch 得根，提示传压缩串和 budget 0，结构传压缩串和 budget a.cap，原串传 writing b.cap a.page 和深度 b.page。四路均传当前 trial，旧项及结构用快速森林，原串用完整森林。
- [StepTraversal](../../../Protagonist/StepTraversal.lean) 的 search.normalize、children.normalize 传 w、s，edge.execute、follow.execute 另传规范化所得完整 n 和当前行 l。ask 保留地址，调用 request。未中写入 original 对 Round.program 的 normalize 或 execute 完整结果，含错误。提示左起短路，森林先算右尾，按原槽返回。执行合法性依赖正式枚举，表级人为反例不主张可达。
- 查生成 C 中上述入口、lookup、getCast?、decEqKey、logBucket、valuesBucket、插入扩容与两种正式操作，未见标签打印参与定位。[原静态检查](edge-review/check.py) 的 inspect_c 通过，包含回调实参及调度无直接绕行检查。
- 核验 hint_eq、full_eq、visit_eq、priorItem_eq、workItem_eq、one_strip、advance_strip、run_strip。[SessionCheck](SessionCheck.lean) 的 real_chain、batches_link、verified_chain 连接成功批次与 onceScope。空表安装后每键逻辑未中至多一次，已有项为零。absolute 保持已消耗数与剩余旧项之和。擦表等式不证明物理调用数。所查根传递公理并集仅 propext、Classical.choice、Quot.sound，Hashable 实例仅 propext，无 sorryAx 或新增公理。

## 复验

在 lean 目录构建后执行 `lake -f protagonist.toml env lean audit/joint/reuse/BucketCheck.lean`。本轮用隔离构建库设置 LEAN_PATH 运行同一文件。

- 新增反例通过，含消息、after、next、同长日志换序且末项相同、重复位置、64 个同桶异键提交后反查、缺项、模式席序、Normal 环境、空值类型及集合类型和种类、调用未返回、嵌套值手算。原 [StepCheck](StepCheck.lean) 碰撞前提、输入形状故障、静默步及有序来源配对原样通过。
- TraversalCheck、IntakeCheck、GrantCheck 通过。原生 continuationCases、SessionCheck、InitCheck、EdgeReview 退出 0，含重复旧项、失败回滚重试和改深。原 protocol 函数的 15 行与独立 6 行对照通过。
- 用 [bench.py](edge-bench/bench.py) 的 controls() 与 reference()，保留预期摘要检查。分别以全新候选进程输入每组拼接的原请求字节，将完整 stdout 与该组 lines 拼接后 UTF-8 编码比较。c0 为 open 加 13 次 more，14 行 6105 字节。c1 为 open 加正常 append，2 行 1205 字节。两组完全一致，退出 0。未执行旧摘要锁定的整套基准。
- Projection 牵涉长证书，按任务分工中止。完整 InitProtocol 因缺 Projection.olean 未通过导入。仅在内存取 coverage 之前的原声明并去掉 Projection 导入，more_eq、handle_eq、request_eq、request_congr、start_projection 类型与公理检查通过。未重验 coverage、全历史投影及公平性长链。仍依赖正式初始化、枚举、观察与投影忠实等前提。

下一轮需独立复审、长证书、实际查写计数、36 条等工作量计时和内存复测。不得据此认定提速、整项验收或发布。
