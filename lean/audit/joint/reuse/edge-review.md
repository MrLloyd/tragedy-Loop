# 主人公联合求解器单步复用独立复核

2026-12-30。**3.3、3.4 中同计划正规化与执行复用的接线通过本次分项复核。第 4 组未签结，不启用。** 未发现候选在所查路径上误用许可、漏交历史、重复执行已命中单步或改写计费。不能把这个结论扩大到全部白名单、独立身份认证或性能。

## 复算和版本

在仓库根目录用 Windows x64、Python 3.12、PATH 中的 Lean 4.19.0 和 leanc。第一条只跑候选、生成 C 和新增专项，第二条含第一条及长证书。

~~~powershell
python -B -X utf8 lean/audit/joint/reuse/edge-review/check.py
python -B -X utf8 lean/audit/joint/reuse/edge-review/check.py --full
~~~

[复算脚本](edge-review/check.py)在 lean 下调用 `lake -f protagonist.toml build protagonist continuationCases`，完整模式另建 Protagonist.Fairness 和 Protagonist.Projection。解释检查用 `lake -f protagonist.toml env lean audit/joint/reuse/GrantCheck.lean` 等。带 main 的专项编译到本树临时目录，仅借用 continuationCases 的依赖对象，移除其主对象。组合证明用 lean --stdin。两份提案分别用根目录的 `.\openspec.cmd validate deduplicate-joint-rule-search --strict` 与 `.\openspec.cmd validate implement-joint-rule-pruning --strict` 通过。

本次从空 .lake 构建。实测 SHA256 如下。

|对象|摘要|
|---|---|
|protagonist.exe|6a6296567f5fdd842039e037eaf298e6f7131ec29afec6de1fffceee4aa169c3|
|continuationCases.exe|e506834b8a0c3a450b90891dd113fbb9da8cadcf227b80c991e98c4810abd855|
|Schedule.lean|d76e924864db398f67e71965454f80ec9d01be19b0b27233d7c3a3d44f985cf4|
|Protocol.lean|a1f50bccc8a3eb4b29473edc7c95a27cebe163820c421d92acfa67adf77f4deb|

题给 02cf005（3aecd34、f02278f）候选摘要吻合。[授权记录](grant-check.md)标注 3aecd34。Git 拒绝工作树所有权，元数据在本树外，未变更配置，无法独立证明提交祖先或逐提交差异，包括 d6955f0、5d2a838。基线取本树[原定义](../../../../docs/inverse/solution-space.md)、[冻结表示](../../../../docs/inverse/joint-reuse-fixed.md)、[位置](../../../../docs/inverse/joint-reuse-representation-check.md)与[深度](../../../../docs/inverse/joint-reuse-depth-check.md)的约束，直接核对保留的 page、batch、search、forest 和原始成功关系。[核签](../../../../docs/inverse/joint-reuse-signoff.md)只界定可审对象。[清单](../release.json)仍锁定 7c9b2169 开头的程序。根目录运行 `python -B -X utf8 lean/Protagonist/run_protagonist.py` 实得摘要不符、退出 1。下述候选直测只用于隔离验收。

## 权限与旧记忆

依[架构](../../../../docs/architecture/README.md)第 02、05、09 节及 ADR-002、005、006、007、008、009、017、018、019，从 [Main](../../../Protagonist/Main.lean) 的 serve 空记忆逐行进入 [request 和 handle](../../../Protagonist/Protocol.lean)。输入只有控制和初见、授权列与组。正向决定合法性，求解器比较观察。无 UI、房间、决策器、主持资料或验收模块反向依赖。[同时结算问答](../../../../facts/data/faq/bd92ec86ba1479f6.json)只涉及效果结算，选择组可见性采用 ADR-019 项目裁定。外部授权意愿由调用者负责。

|分支|实参和状态去向|证明边界|
|---|---|---|
|解析、字段、正额度、版本或扩展失败|invalid 留整份 old。outside 返回 outOfScope。两者都早于临查包装|[新增检查](EdgeReview.lean) version_source 对任意成功 versioned 同时还原原会话和请求中的版本数值；不从版本号推断身份|
|正常 open、append|联合要求显式席号、顺序 0/1/2 和真许可。追加同时扩展原查询和 recorded 的各列及组。start 新表，installGrant 再读原请求后才 run|[IntakeCheck](IntakeCheck.lean) accepted、conflict 追到 seatsFor。脚本将 accepted 与 [SessionCheck](SessionCheck.lean) start_query、install_ok 及 start_covered 合成 accepted_install。建计划成功且旧项有锚点时，安装一定成功并给出 Covered|
|more|仅接受 op、work、version。沿用整个旧表，不经重新授权|[GrantCheck](GrantCheck.lean) every_prefix、runnable、joint 从空记忆归纳出可运行计划的受理行、许可和席序。证明存在来源行，不断言行唯一|
|auto 录制|仅追加且 logOnly、双方无冲突时改 recorded，其他字段包括许可不动。more 仍跑旧目标|record_covered 保持覆盖。下一次改写录制列被拒绝|
|冲突|blocked 新会话没有许可、旧项或命中。run 直接 contradiction，more 仍不推进。再追加重新受理|blocked_no_work 对任意额度成立。初见冲突依据公开字段单值，LL 另依赖首轮唯一双射、无绕行与完整发牌记录，未在此重证|
|临查、执行失败|commit 出错回 old。临查在 commit 后无条件返回 old，置空答复版本并标记，试算失败也适用|[InitProtocol](InitProtocol.lean) handle_eq、request_congr 比较擦除共享族和表后的新记忆与压缩回复。该等式单独不能证明物理隔离或新授权安装无额外拒绝|

Scope 的布尔索引是 grant.isSome。单席缺授权字段时许可值为 false，安装的是 some false，索引为 true。start 到安装之间的空表、blocked 和手造 Session 可有 Scope false。实际普通新请求只在安装成功分支进入 run，more 的活动会话由上述归纳排除空许可。录制、失败、拒绝及临查不能把试算表变成下一次正常表。旧冲突即使进入追加，其 saved 为空，满足锚点前提。正常旧项由 Covered.sound、ValidHit.anchor 和 transfer 沿扩展传递。此处是逐分支合成论证，未声称 GrantCheck 自身证明了 Covered。

版本 v 同时填 owner.session、instanceId、version，三项实现版本固定为 1。**数值并不全局唯一。** 从版本 1 临查、随后正式追加均可内部取 2，甚至两次同输入临查可令全部数值相等。隔离靠每次新建空表、不可变返回和无全局查询表。若未来按这些数字共用存储，须另给会话与试算实例的唯一性及撤销证明。当前未跨追加沿用纯表，旧 saved 只作优先项。

## 路径、计费与等价

四席九配置，取任一主人公单席或明示三席，限初见或正常首轮复原后至首次决战入口或直接终局。固定原串 w，解析后由同版 Flow.beginGame 初始化并核初见。Installed.starts 连接合法解码及制作谓词。只取从该根重放成功、在同一末点逐席消息和组向量串全等的有限标签列 h。空史、秘密、自动、重复和静默后继均可停。公开游戏键不能倒推原串和路径。

令 m 为目标最长列长，b(c)=c+4m+16。[调度](../../../Protagonist/Schedule.lean)在无旧项时取 n=turn/3 向下取整，(c,i)=diagonal(n)。对照 workItem_eq 的右侧 batch 和 page_eq，逐项得到下表。

|来源|实际串与根|深度、顺序和计费|
|---|---|---|
|P，余 0|initial.get n 的 compress，再由 Init.fetch 按原串解析|b(0)，先全等，再前缀和深度，按 nextRows 正序至首中。首中后未访兄弟未作完成标记|
|F，余 1|layer c 的第 i 项，同样压缩后解析|快速森林 b(c)。turn=4 取 (1,0)，即使无仙人整族相同仍用 4m+17|
|U，余 2|令 (L,d)=diagonal(c)，直接取 writing L i|原域 n.labels 每位置，深 d。turn=2 空串解析失败仍消费一项，不伪造单步票|
|A，旧队首先|Hit.writing、candidate、完整旧态及日志，不重压缩|快速森林 b(0)，以 consumed 编绝对号，每项加一并出队，turn 不动|

P/F/U 每项成功加一 turn，包括空族、坏串和全表命中。初始化失败与无合法制作分开。A 不消耗新域。每批按整项收费，accept 把命中列逆序前置，run 只对新增段逆回并按旧键和本批首见过滤。失败的第二项会连第一项试算一起撤销，已提交的前一请求不受影响。

[单步键](../../../Protagonist/StepReuse.lean)区分操作、完整 w、State 含控制与全日志，执行另比 Normal、Label。散列只选桶。不同模式、深度与目标不决定纯步的值，决定是否访问该步。未缓存聚合结果。命中返回完整带证 Cell，未中写 delta。实际下一项沿用含 newest 的 Trial，未用 resume 跨计划合并。一次未中上界只及同计划连续成功链，失败或临查后重试另算。

[遍历](../../../Protagonist/StepTraversal.lean)的逻辑地址以本次计划及来源、turn 或旧项绝对号为根。第一处不同调用点或列表下标给出不同帧。去掉相同父前缀、读取下一帧即可逆选子调用，归纳到最后一槽；frame_inverse 机械核对其中的 follow 同父情形。先后次序从 newest 反读。P 的 index、occurrence、slot 同为原下标。森林先算右尾，occurrence 为右尾长度，结果仍左接右。正规化和执行用局部槽 0，递归接槽 1。失败边不计成功步，P 先错后中仍带失败，先中后错不访后者。森林合并计步、cut 和失败，若失败即使有状态也不交付。深零仍查本点，正深先递归再前置全等本点。空尾和短路无额外单步票。地址唯一限给定计划的逻辑访问，单凭日志或输出键不能重建重复槽，撤销重试也可复用旧地址。

反向完备只需 U。若当前前缀失配，后续追加无法修复。否则长度至多 d 的真尾分为空尾和按每个首标签位置接回的子尾。成功重放保证首标签在原域，余深减一，末点全等保留。反向每个返回子尾从同一父态接回，故既不拼接不同席的历史也不截断静默。对应 [forest_complete、forest_sound](../../../Protagonist/HistoryProof.lean)。P/F/A 只需可靠，旧项不完备或无共用整步切点时新 U 仍从头覆盖。

取 writing_surj 的长度 L 和编码 i，d 为史长，J(x,y)=tri(x+y)+y。两次 fair 给 U 的 turn 为 3J(J(L,d),i)+2。[universal_iff](../../../Protagonist/Equivalence.lean)与 [pending_iff](../../../Protagonist/Fairness.lean)保证已存和未访域覆盖。起始旧项 r 个时第 r+turn+1 个成功工作项已覆盖此格。advance_add 串接累计额度，[per_history、report_iff](../../../Protagonist/Projection.lean)分别给逐串逐标签双向等价及每批新增键无重、均有真证人。脚本的 many 从 Covered 和成功 Batches 同时取得后续覆盖、计划、版本与逐键 Chain 上界。有限深度、有限标签列、有限 work 给单批终止；持续正额度同版成功才保证最终覆盖。无限换版、进程中断和物理内存耗尽不在该命题内。

## 生成 C 和有限实测

完整脚本退出 0。两个长证书及其正式依赖编译成功。continuationCases、FamilyCheck、InitCheck、StepCheck、TraversalCheck、SessionCheck、IntakeCheck、GrantCheck、InitProtocol 和 EdgeReview 均通过。脚本按各文件 #print axioms 检查依赖，另在内存中组合受理、安装与跨批证明，所查根未超出 propext、Classical.choice、Quot.sound。无公理依赖的根不计入脚本打印的有依赖根数。此检查限列出的根。

在 .lake/build/ir/Protagonist 下核对 4.19.0 产物。Protocol.c 的 handle 生成分支先验 versioned 或 intake，正常新计划两处 start 后均有 installGrant，错误回 commit，无跳至裸 run 的回退。Schedule.c 的 one 一次 workItem，按分支到 priorItem 或 visit。visit 一次 fetch，dispatch 只有成功根到 rooted，各互斥分支取一次 hint 或 full。StepTraversal.c 的 first、allRows 只对第五参 x_5 调 lean_apply_3；第四参 x_4 是包裹原 search 或 forest 的规格闭包，只沿递归传递。ask 一次 request。StepReuse.c 中 lookup 返回空的分支才调 original。Schedule.c 仍有原 suggest、examine、continueAt 等函数体，不能据符号存在推断候选重复运行。静态脚本只检查部分调用点，其余为本次人工核对。

[单席输入](../example.jsonl)首行经真实 request 建计划，每次 work=1。按时间反读 newest，逐键检查此前是否出现、票地址无重复及 delta 大小。下表的命中史为累计 saved 长度，包含同键多次命中。A 在新计划从零计。最后一行另从 P 后的会话注入两个相同旧项。

|本项|正规化请求|执行请求|未中|复用|累计命中史|
|---|---:|---:|---:|---:|---:|
|P|86|86|172|0|1|
|F|497|625|950|172|113|
|A 首项|1|1|2|0|1|
|重复 A 第二项|12|19|0|31|25|

**实调交叉检查。** 脚本只为临时 EdgeReview 测试程序重新链接一份带计数的 StepReuse.c 副本，替换响应文件中的对应对象，候选 exe 和 Lake 文件保持原样。在 request 入口记录操作及未验证索引异常，在正式 normalize、execute 调用前分别写入不同字符。P/F 的 1294 次请求与 497 次正规化、625 次执行按事件顺序逐个吻合；整次专项未检测到 Scope false 请求。插桩前后专项输出相同。这里验证操作顺序和次数，未在 C 层独立序列化键。A 的表格数字来自运行票。上述结果不能外推到 36 条工作量或给出速度结论。

- 独立启动候选进程，单席 open 后分别临时联合 open、单席明示 true 临时 append，再做缺省 false 正式 append。两次临查回复版本空，正式版本 2。再验过期、缺席号、逆序、联合授权不足、全零组、more 夹带授权字段及重开。15 行中抽出 6 次正常请求，与另一进程只送这 6 行的完整 JSON 逐次相等。联合输入取 [spent](../fixtures/spent.json) 的 views 加席号，未提交制作或标签。
- 单席录制末尾加构造的暗置消息，再以未扩展录制的旧列追加，得到 invalid。随后 more 与直接走 F 票序相同，录制仍在。第二项坏控制栈使合批 failed，重试一项与只做第一项的票和路径一致。重复队列第二项全命中仍收费并交付空尾。颠倒日志而保留长度不命中。构造队列、消息和异常控制点只检验分支。
- 自然 U 早期只测到空串。另给原域遍历提供真实命中态，深 0、1、2 和原 forest 比较全部状态、步数、剪枝与错误。既有 [TraversalCheck](TraversalCheck.lean) 补深 4、静默尾、重复标签夹错、首中短路和异串，[StepCheck](StepCheck.lean) 补全部有序来源配对。合成原域位置不冒充真实 turn 已枚举到非空合法制作。

## 仍未签结

没有找到需要修改业务的单步反例。不得据此宣称所有嵌套操作只展开一次。例如合法串首次进入 Init.compute 先调 Casting.parse，Flow.beginGame 内再调一次，生成的 Initialization.c 和 Rules/Flow.c 均可见。后者属于正式正向内部，冻结范围排除该项。若扩大计数范围，必须先证明替换传入值后的错误、顺序和结果等价。其他聚合调用、跨计划共享、关系队列、全部地址还原的统一 Lean 定理、完整协议可达性与 Covered 的单一定理、外部授权和资源上界均未由本分项证明。有限复算无法替代来源与规则转写审查。未跑 36 条或性能长测，未改业务、提案、数学稿、事实库、正式清单及已验收记录。
