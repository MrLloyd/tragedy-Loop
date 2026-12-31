# 第五层本次核查基线

[本次变更](../../openspec/changes/complete-joint-rule-propagation/tasks.md)第一组。以下系动手前只读核查。数学目标见[解空间](solution-space.md)。未签发编码许可或发布许可。

## 职责与版本

[架构 02、05、09](../architecture/README.md)与 [002](../architecture/decisions/002-math-layers.md)、[006](../architecture/decisions/006-executable-model.md)、[007](../architecture/decisions/007-rule-algebra.md)限定合法制作、整步及发布由受审正向表达给出。依 [009](../architecture/decisions/009-seat-status.md)、[017](../architecture/decisions/017-joint-protagonist-solving.md)、[019](../architecture/decisions/019-choice-order.md)，仅主人公联合求解器有本次优化，输入含本次授权列和组，输出是逐历史核验后的游戏键片段。UI、分席适配、决策器、主持数据、事实文件、测试、索引均不能参与运行或提供额外信息。[020](../architecture/decisions/020-joint-propagation-scope.md)仍为提议，须分开处理实际执行进度与依目标、分支、深度的结论。

|对象|只读结果|
|---|---|
|本地工作树|HEAD 为 d8656cfda35a874796093cecc1bea86c17208ff8。起始另有架构 README、提议 020 与本变更。以工作树字节为准。|
|联合源码|Protagonist 目录下 43 个 Lean 文件、启动器、lean-toolchain、protagonist.toml 共 46 件。各文件取 SHA-256 小写十六进制、两个空格、从仓库根起的正斜线相对路径和 LF，按路径 Unicode 顺序连接，UTF-8 摘要为 a84b2a95cffa2752a4dc0221e6b4c768844b584d93df73d260b9f928b8f11237。|
|[正式正向清单](../../lean/audit/algebra/release.json)|清单摘要 1796547071e7607f9e202521c3912960ffa2a9ba179a3296a2f7310dbb1efb73。逐文件核算，源码 426/426、输入 1998/1998、记录 15/15 字节相等。正式 forward 程序目标 931c8fd1c8f11c7343ee024d41d5c6e35feb13c9b4d17411b91776fe335bf5fe。此处未重编译。|
|[当前联合清单](../../lean/audit/joint/release.json)|清单摘要 06e1df8c3c26ca48646b40cc14b4bbe6705b7110a1d3d292eb38c00ee497f04f。启用对象仍为 7c9b21691b716a263c303edc2a385ec54d1342b4703bc2440444b448fc95be28，与[增量候选](../../lean/audit/joint/frontier/README.md)不同。|
|工具|本树 .tools 和原 PATH 无 Lean。仅取相邻工作区 D 盘“惨剧轮回final”目录下 .tools/lean-4.19.0-windows/bin 的 lean、lake 查询版本。Lean 4.19.0 x86_64-w64-windows-gnu，6caaee842e94 Release 与清单一致。Lake 5.0.0-6caaee8，Python 3.12.10。未借其他工作树的源码、缓存或程序。|

## 受理到输出的实线

1. [Main](../../lean/Protagonist/Main.lean) → [serve、request、handle](../../lean/Protagonist/Protocol.lean)。正额度、字段、版本、联合明示授权与席号、[intake](../../lean/Protagonist/Input.lean) 的初见、消息、选择组。空列仅初见。非空须各列含手牌，不接受决战准备发布及答题。仅头部公开矛盾及 LL 非空列字母非双射走冲突。追加同时检正常和仅记录前缀。temporary 丢弃计算后的状态，auto 仅在指定情形只记录，more 直接继续当前版本。失败不提交。
2. [Session.start、makePlan](../../lean/Protagonist/Schedule.lean) → rankedSeed → [prepare、assemble、Make.branch](../../lean/Protagonist/Casting.lean)。首盘若不可读时的提示不具名单排除权。按配置从常量选有序主副线并查询 F2.槽、自带身份。名单含两种延迟分支。普通分配走 Matching，例外和附参另乘日历与各类次序。[restrictSlots](../../lean/Protagonist/Propagation.lean) 只在非空线索的 FS.R3、单 FS.R6、正面主谋筛名。其余线索排序无排除权。
3. installGrant → 有旧版本时 resume → inheritFrom，继承 turn、decks、entries 和已提交试算，重建 prior 与 anchors。run → advance → one → pick，先 prior，再按 turn 模 3 取提示、结构、原串。visit 经 [Init.fetch](../../lean/Protagonist/Initialization.lean) 按完整串取 Json.parse、Casting.parse、Flow.beginGame、agrees。已算根由 stable 携带，制作不合法是空贡献，已合法而初始化失败则整次失败。
4. startDeck → [runPump](../../lean/Protagonist/FrontierRun.lean) → runSweep、runLeaf、runFresh、runEdges 经 ask 取正式 normalize、execute。快速页的 nextRows 取放置支持后可排序，完整页按 [restRows](../../lean/Protagonist/Frontier.lean) 补齐。已核页和未访兄弟共存。finish 过滤 Deck.states 的 exactView，accept 保留原串、全日志和切点，additions 只按版本去已发键，Hit.wire 擦去私文。启动器核清单与入口摘要。
5. 由 Main 递归沿 Protagonist 导入仅达 25 个模块含自身。JointRelation、SlotBridge、ObservationLayer 未在其中。导入 Search 或 History 不代表实际走 Session.page、examine、forest 或首命中 search。旧索引中统一写入的链不能用作本次入口证据。

## 旧证明可复用的边界

- [第四层](joint-pruning-checklist.md)给出条件性保真。旧[第五层](joint-rule-pruning.md)逐项解释需按新 F4、仅初见和同观尾重证。既有[有限表](joint-reuse-relation-proof.md)需逐行构造真实赋值与作用域。propagate_iff 的 Models 允许多值，propagate_stable 另需 Scoped，均不产生同史。两表的外参自由、位置对齐和无限制许可不能移给联立的有限域。
- [FS 专项](joint-reuse-master-quota.md)的逐步前提和来源完整性未由有限路径推出。旧的缺席两次合成例已经区分逐表支持和共同主谋。[固定核签](joint-reuse-fixed.md)要求追加重开，不适合当前继承。
- [Fairness](../../lean/Protagonist/Fairness.lean) 的 Covered.past 只覆盖 since 后的原串完整页，pending_iff 引 late_iff。[逐历史定理](../../lean/Protagonist/Projection.lean)针对任意有 Covered 的同目标会话持续给额度。二者均不能推出提示、结构、已消费地址的局部等式。原始历史的停点不止首命中。增量旧证据的 [调用实参](../../lean/audit/joint/frontier/calls.md) 限原调度。

## 发布条件存在交集为空的部分

核对 [同一输入](../../lean/audit/joint/example.jsonl) 摘要 d084be999e94f454c738c7bc28ee80ec54b1cbdae39419bba7bedaf39d62c881。本机 Windows-10-10.0.19045-SP0、Intel64 Family 6 Model 165 Stepping 5 与[前测](../../lean/audit/joint/history-before.json)一致。Search、Observation、Stages、Cards 四文件字节亦一致。本树未重现增量旧机的换行及处理器差异。

[history_cost.measure](../../lean/audit/joint/history_cost.py) 对同一进程三行请求逐项取 results 的 key，[history_gate.check](../../lean/audit/joint/history_gate.py) 要求逐次列表与前测相等，所以长度必为 (1,0,1)。[release.py](../../lean/audit/joint/release.py) 的 record 分支先调该检查，再经 exercise 以相同字节程序、同一三行、空会话强制长度 (1,1,0)。标准输入缓冲不能影响确定性的 request 折叠。第二项同时等于 0 和 1 矛盾。不能改写历史、伪造记录、依调用环境分流或豁免任一检查。此项阻止发布，独立于数学证明和工具链。
