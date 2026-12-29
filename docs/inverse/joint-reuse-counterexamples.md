# 联合搜索复用的独立反例审查（2.1）

## 结论

可以共享已证实参相同的纯计算。要取消另一项搜索，须进一步证明其每个原串、带标签前缀、可停后缀和未决续行都能还原。仅相同游戏键、公开盘面、首命中或旧版空页均不足。以下是对[任务 2.1](../../openspec/changes/deduplicate-joint-rule-search/tasks.md)的独立推导，尚未签核拟用表示。按[架构第 02、05 节](../architecture/README.md)和 [ADR-017](../architecture/decisions/017-joint-protagonist-solving.md)，合法性仍归[正式正向程序](../../lean/Rules/Round.lean)，求解只读授权记录。

## 证据与反例

从[原定义](solution-space.md)展开存在量词。固定九配置任一、单席任一或明示三席，令 E(a,H) 为所有合法原串 w 与从其初态出发的有限原始成功标签列 r 的对，要求初见、逐席消息和选择组串恰好等于 H。允许零步，正常首盘复原后止于首次决战入口或直接终局，初见可独查。遗忘 r 并取剧本类得到 S，在游戏键适用域再按[判同规则](script-key.md)投影得到 Q。反向每个成员按定义都有这样的证人。一个键的存在量词不能指定将来必须使用哪条历史。[逐历史目标](../../openspec/changes/deduplicate-joint-rule-search/design.md)

### 有正向重放依据的例子

下列步数来自仓库已有[对照记录](../../lean/audit/joint/history-cases.txt)和[验收场景](../../lean/audit/joint/history-verification.md)。本次独立比较了夹具字段与执行断言，未重新构建。最小性指破坏所述判据所需的局部差异，不主张全游戏最短路径。

1. **一个隐藏选择足以改变续行。** [same](../../lean/audit/joint/fixtures/same.json) 与 [spent](../../lean/audit/joint/fixtures/spent.json) 制作相同，分别为 92、90 步。前 90 个标签仅第 33 个不同。前者用大小姐的[主谋能力](../../facts/data/identities/c6319a0ee0d7bd24.json)，后者用[流言四起](../../facts/data/rules/8ff617a0561ece90.json)，均给学校增密。第 38 步 completed 已不同，第 90 步联合观察仍相同。前者第 91 步选 FS.R6 给学校增密，随后自动步。后者已用掉本轮次数，[disposable](../../lean/Rules/Acts.lean) 要求轮内次数为零。[consumed、alternative、slices](../../lean/audit/joint/HistoryCases.lean#L258) 对新目标余深 2 得到未耗支 1、已耗支 0。先送已耗支再送未耗支，首批空 partial，次批恢复一键。只留第一条会丢掉第二条原史，即使另有页最终补回该键也不满足 E。这里的旧列表由测试显式构造，未断言真实请求总按此顺序命中。
2. **一个静默步已足够。** [placement](../../lean/audit/joint/HistoryCases.lean#L246) 在第 4 步以自身观察查询，余深 4 有长度 4 至 8 五个停点。只取 4、5 就能区分首命中与完整展开，也能区分余深 0 和 1。反向把深页全给浅页又会越界。[search](../../lean/Protagonist/Search.lean) 在全等时立即返回，[forest](../../lean/Protagonist/History.lean) 在前缀成立时同时保留本点和子树。两者连同一根的返回类型都不同。
3. **两席各一次选择就能区分三种组序。** [LL.E2 重放](../../lean/audit/joint/choice_order.py#L85) 中两席都选女学生，扣除共同前缀，组串分别为 [(1,0,0),(0,1,0)]、反序、[(1,1,0)]，三列消息相同。少于两条回执无法产生这三种关系。单席投影删零后相同，禁止据此补联合顺序。另有 LL 的 ABC 与 ACB 对席 0 同观，若拿联合过滤结果回填单席会漏史。[ADR-019](../architecture/decisions/019-choice-order.md) · [权限场景 01](../../lean/audit/joint/history-verification.md) · [逐列与组检查](../../lean/Protagonist/Observation.lean)
4. **一个整步内的缺口。** [第 14 步记录](../../lean/audit/joint/history-boundaries.md)中单席[从 9 条跳到 11 条](../../lean/audit/joint/history-verification.md)。由[消息单调性](../../lean/Protagonist/Observation.lean)该路径从未恰有 10 条。截到 10 是人为请求，11 才是此步真实交付。对这条路径旧目标无停点，新目标有停点，沿用旧负结论会误剪。[协议试验](../../lean/audit/joint/history_protocol.py#L60)只观测旧批为空、补齐后与重开相同，不能推论旧目标全域无解。

### 提前传播的边界

[实际传播](../../lean/Protagonist/Propagation.lean)先由 gainsOf 检查 FS、名单白名单及无友好声明，按⑤盘面读取增密位置和当时同区者。restrictSlots 的专门限制只落到 FS.R3 配单项 FS.R6 的主谋槽。[makePlan](../../lean/Protagonist/Schedule.lean)还会调整顺序。上述学校一例说明第一次增密不能唯一认定流言，也不能唯一认定同区。同轮两次都只能靠流言才与限次冲突，不同轮不可共扣。若尚未确定移动后的区域，须对所有可行位置取并。以无反馈排除还须证明该席必收、整步已交付且未被中断。[规则来源](../../facts/data/rules/8ff617a0561ece90.json) · [传播要求](../../openspec/changes/deduplicate-joint-rule-search/design.md)

反向也会出错。[医生对照](../../lean/audit/joint/history-cases.txt#L1)中患者案增不安有 4 个停点，改减后未发生有 1 个，但增后未发生为 0。男学生案增后未发生为 1。把患者案两种选择各拿一半会制造假证人，把患者案结论套给男学生又会漏解。限于第 37 步后 9 步内的对照。

抽象地，二值 x、y 同时要求 x=y 和 x≠y，各关系对每个值都有支持，合取却无解。另取 x=y、y=z、z=0，按此顺序只扫一轮会留下 x=1。前例反驳把稳定当命中，后例反驳固定一轮，延长等式链可反驳任一固定轮数。两者是对[关系支持定义](../../lean/Protagonist/Propagation.lean)的逻辑检验，不声称是合法对局。

### 入口与共享矩阵

[Main](../../lean/Protagonist/Main.lean) → [serve、request、handle](../../lean/Protagonist/Protocol.lean) → [run、advance、batch、page](../../lean/Protagonist/Schedule.lean)。先试有限 prior，再按 turn 模 3 轮转提示、结构、原串。Memo.correct 只证明同目标、完整根和余深的 search 报告等式。此调用链没有调用 reuse。下表依据[调度实参](../../lean/Protagonist/Schedule.lean)、[标签域](../../lean/Protagonist/History.lean)和[写法枚举](../../lean/Protagonist/Writing.lean)推导，描述错误合并的风险，不指称已有缓存故障。

| 请求范围 | 可复用的最小工作及不可省略的区别 |
|---|---|
| 提示内部 | 同参数 search 可复用首报告。两个兄弟首个命中即停，另一个未查，不能标全树完成。 |
| 结构内部 | 同一 fast 域、目标、根和余深的完整子树可共享。第 4→5 步说明须标深度，保留边界待扩点。 |
| 原串内部 | 同一原串可复用解析。合法 JSON 前加一个空格仍可解出同一对象，两个 w 已不同，必须分别挂回地址。[解析入口](../../lean/Protagonist/Schedule.lean) |
| 追加内部 | 同目标下相同完整续点可共享后缀计算，逐来源还原。第 90 步两条同键续点不能替换。 |
| 提示 × 结构 | 同一压缩串可共用初始化，首命中未覆盖静默尾和兄弟。 |
| 提示 × 原串 | 相同实参的已执行边可共用。提示未枚举的异写和未访边仍归原串页。 |
| 提示 × 追加 | 旧首命中可供重验。新增一条可见消息即使旧停点不再全等，也可能由其后继命中。 |
| 结构 × 原串 | fast 取 nextRows，原串取 n.labels。只共用同一已验证边，整页替换另证过滤、去重、顺序与重数，不能拿结构代表注销原串地址。 |
| 结构 × 追加 | 同一状态可共用目标无关的正向步。根深 d 走 k 步剩 d−k，追加从续点另给预算，二者覆盖范围须分别记账。 |
| 原串 × 追加 | 重验过的前缀可接新后缀。第 14 步的缺口说明即使旧页完整，也可能必须从根补查。 |

### 抽象失败模型

下列是对[待证设计](../../openspec/changes/deduplicate-joint-rule-search/design.md)的最小调度实验，均未认定为正向可达故障。

- A 在算，重入 A 等自身完成，单节点即死锁。即使禁止自环，A 等 B、B 等 A 仍可死锁。将不同余深折叠成同项会抹去递减依据。要求等待严格指向更低良基秩，或拆出独立可执行工作。若每批都让新提示抢先，单个旧地址仍会饥饿。[现行公平性](../../lean/Protagonist/Fairness.lean)
- 一个已查兄弟和一个未查兄弟足以反驳部分页当完成。若每次淘汰后只从第一兄弟重来，集合覆盖看似不变，第二兄弟却永远不可达。须保存进度或证明重建不造成无限重复。[续行规格](../../openspec/changes/deduplicate-joint-rule-search/specs/joint-inference-reuse/spec.md)
- 一条边求值失败就能区分失败与空树。更强的检验是一子命中、另一子失败。若完整展开，Forest.join 对失败取或，checked 拒绝整页，首命中短路可能根本没访问失败子。不能用任一报告代替另一种操作。候选原串解析失败可为空，请求解析失败为 invalid，求值失败为 failed 且保留旧会话。[执行与合并](../../lean/Protagonist/History.lean) · [checked](../../lean/Protagonist/Schedule.lean) · [事务边界](../../lean/Protagonist/Protocol.lean)
- 抽象两席依次只发给甲、再只发给乙。旧列取甲空乙一，新列各一，分别为前缀却无共同切点。即便组串都空也会失败。另一个风险是临查与下一次正式追加从同一旧版计算相同候选版本号，目标却不同。仅按版本缓存会串用结果。[临查和 recorded 分支](../../lean/Protagonist/Protocol.lean)

## 足以保持等价的条件与推导

以下为条件命题，覆盖[设计所列九配置和四种权限](../../openspec/changes/deduplicate-joint-rule-search/design.md)。没有证明未来具体结构已满足条件。

1. **表示。** 固定受理的 a,H，将每个待办解释成原串地址、完整标签前缀、正式续点、逐列和组游标、模式、余深与未扫区间所允许的真实完成集。令 V 为已验原史，P 为全部待办，始终要求 V 与各待办完成集的并恰为 E，且 V 中每项已验证。允许重叠，另存每个调用者的次序和重数。根覆盖由[原串满射](../../lean/Protagonist/Writing.lean)和[对角调度](../../lean/Protagonist/Schedule.lean)给出，提示不承担完备性。
2. **删除。** 每条真历史须诱导同一赋值 v，初域包含 v，每个启用关系在 v 内有支持行。故修订时 v 的每个受检值至少还有这一行，归纳任意轮都不删真史。有限层初排全部关系，严格收缩才重排全部受影响项，按域大小、队长字典序下降，排空后无失效关系漏检。暂停须保留队列。无来源证明时保留分支。[preserve](../../lean/Protagonist/Propagation.lean)
3. **展开与替换。** 对余深归纳。零深仅验本点。正深把完成分为本点和按首标签分开的后缀，前缀不合由 [fits_of_replay](../../lean/Protagonist/Observation.lean) 排除。本点命中仍展开。共享须在同会话权限内逐操作核对规则与表示版本、原串、完整状态含日志和控制、参数与区间，查询相关项再核对目标、组、游标、约束、模式、版本和余深。散列命中后比较实值。省字段须给出双向还原，既能把每个共享后缀接回各自合法前缀，也能把每条原后缀映回共享项，保留所有未决地址、错误和所需顺序重数。如此替换保持并集，成功后才提交。[历史展开](../../lean/Protagonist/History.lean) · [发布投影](../../lean/Protagonist/Projection.lean)
4. **追加。** [同授权、同初见、各列和组串完整扩展](../../lean/Protagonist/Input.lean)只是受理条件。仅从旧前沿续算还须对每个新证人存在一个整步切点，使该历史的所有授权列及组在同一点恰等旧目标，且该前缀已覆盖并能公平续到所需深度。正向拼接后重验全等保证无伪史，反向按该切点拆开保证无漏史。条件不足就补更早已证完整根或全域。旧正负判断均需重验，清空发布去重集，重分组用 open，临查隔离，自动记录不能代替搜索目标。[增量条件](joint-increment.md) · [当前协议](../../lean/Protagonist/Protocol.lean)
5. **最终覆盖。** 并集不变量单独不足。固定版本持续 more，要求每批有限、旧优先项有限、等待良基且每个有限地址及其恢复任务最终获服务。给定任一证人，选能写出 w 且深度至少为标签长度的通用格，有限分支上按深度归纳最终到达停点。故无故障持续运行时累计 V 包含 E，反向由逐步验证成立，再投影得 S、Q。只有全域反证才能报矛盾。现行 [eventual_hit](../../lean/Protagonist/Fairness.lean) 不能自动覆盖新等待策略。

## 开放问题与待核清单

- [逐规则传播](../../openspec/changes/deduplicate-joint-rule-search/tasks.md)仍须逐键交付来源、最早可用点和共同赋值证明。哪些省略字段能在全部后继上保持等价？
- [共享方案](../../openspec/changes/deduplicate-joint-rule-search/design.md)须给出部分项的所有者、等待秩、深度差额、淘汰恢复和多调用者解码。如何同时保证有效工作只展开一次及每个地址最终获服务？
- [架构验收](../architecture/README.md)仍须独立交叉签核、Lean 全称定理、实际调用前提与入口对应、差分和性能复验。上述反例不证明新实现已正确或已提速。

