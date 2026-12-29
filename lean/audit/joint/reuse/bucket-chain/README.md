# 分桶后从协议到逐历史覆盖的隔离复验

2026-12-30。仅为[去重任务](../../../../../openspec/changes/deduplicate-joint-rule-search/tasks.md) 3.3、3.4 和 4.1 的分项证据。**不启用，不签结整项。** [上次验收](../bucket-check.md)中断的长链本次已通过。141 个声明逐一核对类型及传递公理，并集为 propext、Classical.choice、Quot.sound，未见 sorryAx。新增[验收证明片段](Bridge.lean)由[脚本](check.py)接在完整专项之后检查。生产不导入验收。

## 构建及复现

Windows x64，PATH 已装 Lean 4.19.0（6caaee842e94）、Lake、leanc、Python 3.12。从根目录用 PowerShell 执行。已有同树构建时只需在 lean 目录运行第二行。脚本将全称类型和传递公理打印到标准输出，见[记录](results.txt)。

~~~powershell
Set-Location lean; $env:LEAN_NUM_THREADS='2'; $env:TMP=$env:TEMP=(Resolve-Path .lake).Path; lake -f protagonist.toml build Protagonist.Projection protagonist
python -B -X utf8 audit/joint/reuse/bucket-chain/check.py
~~~

同树单次构建完成 360/360。按 [lock](../lock.json) 加[分桶前差量](../edge-bench/bench.py)及上次核对的 StepReuse 摘要，双向比对五目录文件集与逐文件 SHA256，共 446 份 Lean 源及 protagonist.toml。StepReuse 为 `7755cbed831d9ca60fa23eff61f379bec306e56b3c2d4fee325396c9d9b430b1`。记录中的汇总对相对路径及摘要字典按 Python 默认 JSON 格式排序编码。新程序与上次分桶摘要相同，区别于[正式清单](../../release.json)的 7c9b2169…，只直接运行隔离候选。静态检查生成 C 的入口、调度、回调参数与未中调用点。专项 SessionCheck 使用候选响应文件去掉 Main 对象后单独链接，临时目录自动回收。未复跑基准或插桩。

## 原定义及调用边界

依[架构](../../../../../docs/architecture/README.md)第 02、05、09 节和 ADR-002、005–009、017–019，按[原始解空间](../../../../../docs/inverse/solution-space.md)、[冻结核签](../../../../../docs/inverse/joint-reuse-signoff.md)与[定位核签](../../../../../docs/inverse/joint-reuse-buckets-signoff.md)复查。前两组核签只授权相应隔离实现。正式正向定义管制作、合法步及发布，主人公只提交初见、本人或明示三席观察和查询控制。UI、分席服务、主持制作、决策器与事实索引均未进入求解。按只读来源约定核对 [Q400](../../../../../facts/data/faq/bd92ec86ba1479f6.json)，该题涉及同时事件，授权选择组另依 ADR-019 项目裁定。

四席九配置，初见零步或正常首盘复原整批后至决战入口或直接终局。固定一个原始 Unicode 写法 w 与一条有限成功标签史 r，包括自动、秘密、重复、中途停点及静默尾。Lean 的 OriginalHistory 取 Json.parse、Start（正式 beginGame 与各授权席首见一致）、replay 和 exactView。后者在同一状态逐席比较规范化消息和选择组各列，保留授权组内的零。不能任意拼接各列见证。剧本类 S 及适用的游戏键 Q 是存在投影，不能由键反推历史。Lean 的 Original 直接比较 gameKey，未另证中文剧本判同商与该函数完全一致。

[Main](../../../../Protagonist/Main.lean) → [serve](../../../../Protagonist/Protocol.lean) 从 none 逐行 request，解析后 handle，压缩并刷新答复后保存下一记忆。工作额度必须为正。按[受理](../../../../Protagonist/Input.lean)、[观察](../../../../Protagonist/Observation.lean)和[授权证明](../GrantCheck.lean)核对如下。

|分支|真实实参、状态及证明界限|
|---|---|
|open|无 base，版本为旧号或零再加一。单席 0/1/2，联合必须 true、显式席号且按 0/1/2。多回执不能缺组，全零、宽度或列和不符拒绝。accepted 后 start，installGrant 重新取原授权位与受众，按 seatsFor 装空私表。Intake.accepted、start_query 与 install_ok 给出许可存在。Prefix 的 runnable、joint 给历史输入来源，不验证外部身份。|
|more|仅 op/work/version，要求原版本。沿用整个会话的 entries、trial、票、旧队列与 turn。未接受的过期请求不混入旧输出。|
|append|核旧版本、受众、初见及全部 headers、席序、消息和组列前缀，还要扩展 recorded。旧 saved 只作新 prior，transfer 只迁移 Anchored，重新核验新目标。新表、turn、saved 归零，U 全域重开。旧空答或浅层负结果不删新层。分列前缀不能推出同一整步切点，例如一步从 9 跳到 11，不能切出 10。|
|自动记录|仅追加且 logOnly、新旧无冲突时更新 recorded，旧目标与许可不变。more 仍算原目标。record_covered 不要求已求解录制内容。|
|临查|正常试算后返回旧记忆，回复版本置空、标临时和边界。可与后来正式追加同号，表按计划隔离。先期校验拒绝仍走拒绝分支。|
|冲突、域外|公开初见不一或非空 LL 字母冲突走 blocked，无 grant、saved 为空，run 不推进。冲突理由的全域语义另需 F4 和 LL 正式双射流程。域外保留原记忆。|
|错误与恢复|解析、版本、授权或扩展错误为 invalid。提交的计算错误为 failed，failed_keeps 恢复请求前整份记忆，含旧 delta 和待办。第二项失败也撤销第一项。重试可再次未中。没有崩溃续帧保证。|

## 一项工作和票

[Schedule](../../../../Protagonist/Schedule.lean) 的 run → advance → one → workItem。令 a = diagonal(turn / 3)，m 为最长授权消息列长度。prior 非空先处理 A，否则按 turn 模 3 取 P、F、U。成功才 accept，将 xs.reverse 前置 saved；有旧项只出队一份，否则 turn 加一。空下标、坏串空答、复用命中都按整项收费。

|来源|原串、状态、余深与逻辑位置|
|---|---|
|P 余 0|initial.get (turn / 3) 的压缩串，hint，4m+16，根 hint turn，左起首中短路。|
|F 余 1|layer a.cap 的 a.page 位压缩串，full 快速域，4m+16+a.cap，根 structured turn。仅 noHermit 给全层等式时共享零层，零层取实际 initial。turn=4 的 cap=1，不能沿用零层预算。|
|U 余 2|b = diagonal a.cap，writing b.cap a.page，full 原域 n.labels，深 b.page，根 raw turn。|
|A 旧项|旧 Hit.writing、candidate 和含全日志的 state，full 快速域，4m+16，根 prior consumed。absolute 给 consumed 加剩余旧项长度恒为初始长度。|

前三路 visit → [Init.fetch](../../../../Protagonist/Initialization.lean) 按同查询原串查完整 Trace。语法错、制作无效或首见不符交空，初始化失败传错，成功经 dispatch、rooted 进入遍历。A 不重建根。visit_eq、priorItem_eq、workItem_eq、one_eq 对应 suggest、examine、continueAt、batch。run_strip 清除表，run_forget 清除共享族。[完整 InitProtocol](../InitProtocol.lean) 的 coverage 保持 Covered，handle_eq、request_eq、request_congr 给投影记忆及压缩回复一致，不能从去表等式推出次数。

[遍历](../../../../Protagonist/StepTraversal.lean) 的 search.normalize 与 children.normalize 传原串和全状态，edge.execute 与 follow.execute 另传本次规范化所得完整 Normal 和行标签。first 左起按 i/i/i，allRows 先右尾再左，按 i/rest.length/i 标原下标、访问序和返回槽，结果左接右。递归路径加站点、执行槽 0 和递归槽 1。重复行按位置交付。无请求的叶、空槽或短路尾不能从票单独解码，需计划、根、原序和调度位置。四源十种无序配对（含自身）都只在同计划同完整操作键时共享单步，余深、输出、未访兄弟与各自地址保留。

[单步表](../../../../Protagonist/StepReuse.lean) 只将有序参数树和日志折入定位量，Nat 0/1 分操作，执行增加节点与标签参数。模式、空值类型、集合种类等仍参与完整判等。delta 优先于 base，未中取 Round.program 正式完整返回，错误也保留。Cell.valid、fullKey 和 get?_insert 按相等键输运。每次都向 newest 头插。BucketCheck.sequence_eq 比较同实例关联试算，[Reindex](../Reindex.lean) 的 round_trip、stream 和 replay_projection 在任意定位下逐键还原有限请求流。真实 more 直接承接试算，无旧布局迁移。固定请求流本身不证明自适应遍历取同一地址序列。

## 从真实断面回到原史

1. 新增 goodHandle 按实际 handle 的 bind 和条件分支验证。goodPrefix 对 GrantCheck.Prefix 归纳，记忆为空，或非阻断会话满足 Covered，或阻断且 saved 为空。后者保证即使从阻断版追加，旧锚点义务也真空成立。activeCovered 把可达且 reason=none 的会话交给 [Fairness](../../../../Protagonist/Fairness.lean)，无需再假设调用者提供 Covered。goodOpen 只对成功安装的路径证明保持，不能单独推出任意输入都能成功建计划。
2. [SessionCheck](../SessionCheck.lean) 从 work_link 到 batches_link 连接真实 Trial。新增 batchTickets 得到每段成功 run 链的最终 newest 等于新增逆序票列接原票列。real_chain、verified_chain 经 Calls.extendScope 和 onceScope 给每个完整键逻辑未中至多一次，起点已有则零。失败回滚、临查丢弃与另开计划不在同一成功链。新增 repeatAddress 构造同一地址同一键连续两次，Calls 成立而票头地址重复。因此该接口不足以证明调度地址唯一。未在真实调度中发现该重复，完整逐位置双射仍缺机器证明。
3. [Equivalence](../../../../Protagonist/Equivalence.lean) 的 batch_ok 只需 prior 中每项 Anchored。P 只保证命中有效，F/A 的 forest_sound 只需合法子域；forest_fast_complete 另要 PlacementLaw 和可达性，不能直接代入所有查询。反向覆盖只用 U 的 forest_complete。取 writing_surj 给出的 (L,i) 与重放长 d，J(x,y)=tri(x+y)+y，格号 k=J(J(L,d),i)，turn=3k+2。两次 fair 还原原串和深度。fits 保留授权前缀，Forest.inspect 即使本点全等也在正深继续，故静默后继未被首中截断。universal_iff 给任意有效 Hit 的格见证。
4. Covered.past 覆盖小于 turn/3 的 U 格。pending_iff 说明 saved 与剩余 U 真命中之并恰为 ValidHit。advance_ok 保持历史且满足旧 turn 加额度加剩余旧项数等于新 turn 加原旧项数。advance_add 与 run_steps 合成有限分批。初始 r 个旧项时累计 r+3(k+1) 即覆盖该格，page_eventually 给充分界。actualEventual 在可达正常会话上给每个真命中正的有限下界，之后任意更大累计额度仍在 saved。要求同目标持续成功正额度，非无限换版、资源耗尽或崩溃恢复承诺。
5. [Projection](../../../../Protagonist/Projection.lean) 由初态空日志和 forest_labels 还原原标签列。actualHistory 在真实可达正常断面用 per_history 将任一 w、r 的存在性与后续 run 的 saved 成员双向连接。这里的 n 可为零，表示已有命中；协议不会受理零额度。key_union_iff 再作键存在投影。report_iff 只对成功正常 run 的原始回复证明 partial、complete=false、批内无重键、新旧键差与证人有效。handle 在外层另加 boundary 或临查标记。wire 传键及 eraseText 后的候选，不传内部日志。

## 反例复算与未决事项

- 新进程 19 行与去掉干扰的 8 行逐份比较完整 JSON。覆盖录制后漏扩展、零额度、逆序、无授权、全零组、临查同号、U 空批后继续、初见冲突及 more、相同消息的同时改先后或反序、缺组与重新 open、过期 more。三个单席各以 3 行对 2 行检查越权切换失败不改后续。新增消息是协议扰动，未声称可达游戏。重开通过也不代表一定有证人。
- 原生 SessionCheck 对比 P/F 两批和合批的路径与票，验 A 连续消费、过期、重开、第二项错误整批撤销。早期自然 U 仅到空串，可解析 U 来自手送 visit。StepCheck、TraversalCheck、BucketCheck 另验同桶异键、换序、异类型、重复行、短路、错误和静默延伸。控制栈故障属合成测试。没有把这些样例外推到九配置所有历史。
- **3.2** 当前 makePlan → [restrictSlots](../../../../Protagonist/Propagation.lean) 的专门限制仍聚焦 FS.R3 配 FS.R6 的主谋槽，未见冻结稿九配置全关系、潜在读者队列与逐表暂停接线。**3.3–3.4** 本项覆盖初始化及单步、票保留、历史、公平与协议断面。仍缺全部嵌套操作、逐地址还原和跨定位自适应执行的统一证书。正规化、执行可达性和枚举使用当前正式定义的证明；从中文来源到全部规则、首见、规范化、LL 冲突、原域与游戏键投影的忠实性未在此重证。编译器、运行时和 I/O 仍属信任边界。
- **4.1** 已复算上述分支，未完成九配置四授权对全部历史与续行的独立差集复验。**4.2–4.3** 未重做实际查写次数、峰值、36 条或新随机追加测量，不作性能结论。**4.4** 仅本目录及交接文件，未变更全项目索引、提案、既有验收或正式说明。**4.5** 证据尚不齐全，禁止更新发布清单或启用。

