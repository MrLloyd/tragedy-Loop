# 同一纯调用只展开一次，逐地址保留历史

**结论。** 固定版本持续成功续算，下述构造的内部证人并集恰为 E，取类得到 S，在游戏键适用域再得到 Q。可共享的单位取正式纯函数的一次求值。每个来源仍有独立的消费位置。证明不要求结构族覆盖所有写法，也不要求每项规则都有提前排除力。[原定义](solution-space.md) · [任务范围](../../openspec/changes/deduplicate-joint-rule-search/design.md) · [验收门槛](../architecture/README.md)

## 1 定理的域与表示

取[配置与制作](../math/foundation/config.md)的四席九配置，任一主人公单席或明确授权三席，初见或首轮正常复原整批后至首次决战入口或直接终局。H 含初见、按席排列的完整消息及非全零选择向量序列。只接收[协议](../../lean/Protagonist/Protocol.lean)经 [intake](../../lean/Protagonist/Input.lean) 验过的输入。仅候选模拟可见其假设秘密，不能读主持状态或其他私信。正向独占合法性，UI、决策器不参与。[ADR-017](../architecture/decisions/017-joint-protagonist-solving.md) · [ADR-019](../architecture/decisions/019-choice-order.md)

令 E 为所有 (w,h)，w 是任意有限 Unicode 原串，Json.parse 后 D 合法，h 是从 I(w) 开始的有限成功整步标签列，末态授权投影等于 H。含空列、秘密步、重复动作、自动步、中断及任意合法静默尾。历史可停在控制点。以[整步](../math/forward/algebra.md)和[正式程序](../../lean/Rules/Round.lean)一致、[观察规范化](../../lean/Protagonist/Observation.lean)忠实于 [F4](../math/foundation/state.md)、合法初始化成功为接口前提。错误不构成不合法证明。[原定义](solution-space.md)

|现有值|解码与须保留的信息|
|---|---|
|[Query](../../lean/Protagonist/Input.lean)、[Target](../../lean/Protagonist/Observation.lean)|audience、header、headers 及有序 View(seat,msgs,counts)。同下标 counts 合回一组，组内零不可删。先 agrees 再按可见列和组逐列 fits 或 exactView。|
|[Plan、Session](../../lean/Protagonist/Schedule.lean)、[Family](../../lean/Protagonist/Family.lean)|seed、plans、allowed 决定 family；保留 size 与 get 的整数地址，函数值用生成环境及版本标识，不能以 size 判同。initial 为第零层。prior、saved 是有序 Hit 列，turn 编址，recorded 单独保存。|
|[制作](../../lean/Protagonist/Casting.lean)、[传播](../../lean/Protagonist/Propagation.lean)|Structure 与 Roster 经 roles、assign、extras、branch 成候选。Branch 是 Atom 列及删除轨迹，Relation 是 reason、vars、rows。域的一个元素不是完整制作。|
|[Hit](../../lean/Protagonist/Schedule.lean)、[Forest](../../lean/Protagonist/History.lean)、[Report](../../lean/Protagonist/Search.lean)|Hit 保留 writing、解析所得 candidate、完整 State。Forest 保留有序 states、steps、cuts、failed；Report 仅有可选首中、counts、failed。两种完成意义不同。|

**拟增加的数学记录。** 来源票为版本、来源、页地址或 prior 序号、原串及页内有序分支下标列。前缀引用指向同 w 的父引用、原标签及其出现序号、成功后完整状态，根指向原初始化。后缀是相对该根的有序标签与发生位置列，空后缀也可命中。游标保存当前帧是否已检查本点、余深、模式、标签列、下一下标、已收结果与计数、父返回槽、队列及剩余预算。完成范围按票和精确区间记录，祖先在所有必需返回槽已填后才能完成。现行 [Session](../../lean/Protagonist/Schedule.lean) 只以整页推进，没有这些页内字段。

归纳父链长度，根唯一，子引用必须由父态对该标签执行成功产生，故解码必得同一制作上的路径。反向按路径逐边建立引用，重复标签取相应位置。由 [forest_labels](../../lean/Protagonist/HistoryProof.lean)，去掉父日志长度后取标签恰还原后缀。不同位置即便解成同一历史也各填原槽，集合化只发生在定义 E 时。共享完整状态时可直接引用结果，禁止把一条日志接到仅盘面相同的前缀上。

## 2 最小完整实参与来源矩阵

“最小”指在此拆分下只带该纯调用的自由输入和必要隔离信息，不主张任意函数的最粗等价关系。外层按会话、权限、规则与表示版本隔离，候选计算再按 w 隔离。以下键均带操作名，逐项结构相等，散列仅定位。对固定 w 可用其唯一成功解析结果引用代替重复存储 j，不能按 JSON 文本重排或游戏键反推 w。[标准化限制](../../lean/Protagonist/Canonical.lean) · [设计](../../openspec/changes/deduplicate-joint-rule-search/design.md)

|纯调用|键内其余实参及可省项的依据|
|---|---|
|[解析与初始化](../../lean/Protagonist/Search.lean)|Json.parse 读 w，Casting.parse 和 Flow.beginGame 读原 j 与固定程序、extra。agrees 另读 j、初态、席序和 header。未拆开的 begin? 取整个 q、j。故追加只沿用无目标部分或重新证实相等的调用。|
|[normalize、execute](../../lean/Protagonist/History.lean)|前者取完整 State 含日志、控制、资源。后者再取 Normal 和完整 Label。Normal 若由同一 normalize 成功引用唯一确定即可引用该项。无目标、余深或来源参数。只共享 execute 返回值，follow 和 edge 另有 visit。|
|[标签](../../lean/Protagonist/Stages.lean)与[匹配](../../lean/Protagonist/Observation.lean)|原 labels 取 Normal，分段另带起止。choicesWith 取 enabled、Target、State、Normal。nextRows 还执行 uniq。visible 取 State 与席号，groupsOf 取席序与日志，fits、exactView 各取完整 Target 与 State。若增量读取则带全部列位置和组位置。|
|[关系](../../lean/Protagonist/Propagation.lean)|support 取完整关系、被查原子和按 vars 及所有行中变量限制的域成员集，因为只测 contains。revise 输出原序过滤列，必须保留原域顺序和重复。整支推进再带 trail、关系列、队列与 fuel。|
|[聚合](../../lean/Protagonist/Schedule.lean)|按查询版本、目标、完整根、剩余深度、search 的 Switches 或 forest 的 fast 分开。若约束参与展开，再带冻结分支、活动关系、位置与请求区间。部分结果另存游标。makePlan 取 q，family 再取 cap，get 再取页号。|

证明为对函数体逐层代换。叶调用实参相等故包括错误在内返回相等。复合调用按同一判定进入相同分支，按原序回填每个子结果，故短路、计数和重数保持。省去的调用者信息只在返回后使用，仍由票提供。实际展开次数单列，逻辑 steps 不因缓存命中减少。[firstHit](../../lean/Protagonist/Search.lean) · [join](../../lean/Protagonist/History.lean)

下表每行双向适用，均先满足上述键。提示 P、结构 F、原串 U、追加 A 分别对应 [suggest、examine true、universal、continueAt](../../lean/Protagonist/Schedule.lean)。

|来源|允许复用|不能据此完成的工作或反例|
|---|---|---|
|P/P|同参首中报告|两个兄弟都命中，先中不证明后者为空|
|F/F|同参快速森林|同页号不同 cap 的族及余深可变|
|U/U|别名地址产生同串同深时的原森林|追加空白的合法 JSON 仍是另一 w|
|A/A|同目标、同旧根同深的快速森林|[同观异耗](rule-FS.md#same)中流言已用与未用的后继不同|
|P/F|同串初始化、同父同标签边|本点命中即停与本点后静默尾不同|
|P/U|同串同边|排序或去重后的首项不代表原域全部出现位置|
|P/A|同父同边，目标相同才共享匹配|旧目标首中可在追加后只满足前缀|
|F/U|同串初始化、同边|fast 与原域次序、重数未证相等，结构代表漏别名|
|F/A|同目标、同根、同深、同约束的快速森林|从初始化起算和从旧中点起算通常根不同|
|U/A|同父同标签的正式步|相同末盘不保证旧整步切点，原串地址仍须覆盖|

现有 [reuse](../../lean/Protagonist/Schedule.lean) 只给 search {} 的等式，Session.page 没有传 Memo。加深 d 到 e 时，已有完整森林可按位置保留深度 ≤d 的停点，在每个仍 fits 的深度 d 叶子补查长度 1 到 e−d 的尾，按树序插回，不能再次收叶本身。已剪分支由前缀单调性不需补，终点无边。每条新增路径有唯一长度 d 前段，故无漏无重。首中报告没有这些叶子，必须重开遍历或恢复独立游标。[森林定义](../../lean/Protagonist/History.lean)

## 3 逐键依赖与有限传播

附表按[逐键目录](rule-coverage.md)的每一个键连接原件和同号推导。直读及间接链以链接行的条件、反查和停止理由为准，字母只标该行显式引用的[共式](joint-rule-pruning.md)，不能当成完备读集。所有行均叠加 O 和下列依赖。按[来源约定](../../facts/canonical/source-policy.md)区分原件、[裁定](../math/coverage/index.md)和本文拟议的传播方式。角色、行动、FAQ 作为[逐卡](rule-cards.md)及[逐题](rule-faq.md)条件参与，不把空字段推成无能力。

|关系与首次检查时机|直接输入 → 间接唤醒与停止界|正式落点|
|---|---|---|
|C 初见后、整份制作前|模组、Y、有序 X、附参、名单域、初区、日历、来源袋 → 槽重数与容量匹配 → 制作身份、例外、事件当事人。未见名单保留延迟登场及全体合法备选|[制作条件](../../lean/Rules/CastingConditions.lean)、[roles](../../lean/Protagonist/Casting.lean)|
|O 每次授权整步|受众、消息位置、组位置、声明和本人回执 → 同时性、来源与参数。沉默仅在必发且已完整越过发布点才可反证|[投影](../../lean/Protagonist/Observation.lean)|
|P 取得手牌、暗置、揭牌或实移各自发布时|实例、位置、禁放与冻结资格 → 结算顺序、邻域、跟随、后续可达目标。未揭牌不补面|[放置](../../lean/Rules/Placement.lean)、[候选域](../../lean/Protagonist/Stages.lean)|
|A 来源资格可算时及每次效果后|制作身份经修正到当前身份、活性、实位、区域、库存、限次、拒绝、批前快照 → 同批请求、保护、死时、登记与重试。可选不用或满额无差均不能凭沉默删|[能力](../../lean/Rules/Acts.lean)、[友好](../../lean/Rules/Friendly.lean)、[死亡](../../lean/Rules/DeathFlow.lean)|
|E 初见筛日期，判定和效果分别收紧|真事件、公开名、当事人、不安、替身、禁令、调用 → 发生记录、分段效果、中断、轮末。调用来源与真实发生分开|[发生](../../lean/Rules/EventOccurrence.lean)、[效果](../../lean/Rules/EventEffects.lean)|
|T 每个段界及轮初轮末|日轮号、旧快照、未决任务、持续量、已耗次数、失败析取 → 下次资格与共享制作。跳过的阶段没有负证据|[轮末](../../lean/Rules/Cycle.lean)、[reset](../../lean/Rules/Round.lean)|

**实例化。** 在每个有限制作层或已解析原串、有限余深内，对每一键按[模组实例式](../math/forward/modules.md)取带守卫的关系。变量名用可逆长度编码区分配置、键、制作或路径前缀、轮日、整步、批内槽、席与字段。制作变量跨轮共用，状态变量分时，来源和替代方案另有选择变量。未到、未选、被截断均有旁路行，旁路只服从本身守卫。不得要求每种来源都成立。对同批先合成请求再投影，不能逐源与总差比较。[同时结算](../math/forward/algebra.md)

可构造保守表的方法是枚举局部有限变量积，保留满足该行必要式的组合及所有未能判假的组合。未界定的文字、自然数、隐藏时点用未知值覆盖，遇未知仅在所有具体化都违反时删，否则留。没有可判条件就取全关系。R 首先连 C，I 首先连制作面与特性、再连实际持有条件，E 首先连日期与真假入口。每次新事实先重建受影响的表再传播，完整状态才可算的条件延至相应正式边。以下是九个会改变依赖范围的具体实例。

|键与依据|首次可用条件及反向链|不可省项与函数|
|---|---|---|
|[FS.R6](rule-FS.md#R6) 与 [I1](rule-FS.md#I1)|⑤定位版图增密，排其他源后取同区或本轮流言。两次不同增密不能都占同一轮限，反限主谋槽|[network](../../lean/Protagonist/Propagation.lean) 的 gainsOf 有名单与友好守卫，restrictSlots 仅 R3 配 R6。[正式能力](../../lean/Rules/Acts.lean)|
|[BTX.R6](rule-BTX.md#R6)|轮初扣除同批其他来源后，以不安增量反查上轮友好与在场资格|首轮无 prev，不能用本轮新友。[Opening](../../lean/Rules/Opening.lean)|
|[BTX+.R13](rule-BTX+.md#R13)|授牌时分偶数轮与末轮，合并 I6 的备选，再回查传谣人容量|同类合授不能计作两条来源都在。[beyond](../../lean/Rules/DealGive.lean)|
|[MZ.E3](rule-MZ.md#E3)|初见保留伪造，效果后分替空、保护再查初区密|公开名不定暗历，现址不定原点。[制作](../../lean/Rules/CastingConditions.lean)与[效果](../../lean/Rules/EventEffects.lean)|
|[MC.E5](rule-MC.md#E5)|实移后用直接指定和实际变区算次日锁，再由次日移动反查|跟随同终点不等于直指。[letter、rememberMove](../../lean/Rules/EventEffects.lean)|
|[HSA.R9](rule-HSA.md#R9)|⑤核实位活卡有效无视，按日限一轮限二回查来源和希望绝望|满额无差仍可能耗次。[plotSites](../../lean/Rules/Acts.lean)|
|[WM.R11](rule-WM.md#R11)|制作连情报商和不同 Y′，轮初表值达到二才换失败条件，跨轮交回同一 Y′|中途表值不决定启动。[reset](../../lean/Rules/Round.lean)|
|[AHR.R1](rule-AHR.md#R1)|轮末若仅此因能败，逆查本轮 E9 或 E10 真发生，再验日期、当事人|调用效果不能填发生记录。[occurred、endReason](../../lean/Rules/Cycle.lean)|
|[LL.R2](rule-LL.md#R2)|每次版图判密按实密加同区活卡实绝减实希截零，反查位置、存活与移动|同一判定量可有多个分解。[areaPlot](../../lean/Rules/DeathFlow.lean)与[神社条件](../../lean/Rules/Acts.lean)|

**稳定性证明。** 固定分支及表集，令真实证人的局部赋值为 v。对每表取该历史实际守卫及所有读值的投影，依表的构造有一整行包含每个相关真原子且行包含于 v。未知用同一抽象映射，未激活取旁路。因此 v 满足 [Models](../../lean/Protagonist/Propagation.lean)。若 v 包含于当前域，逐原子都有该行支持，revise 只删无支持值，归纳每步保持 v。反向收缩从不新增赋值，保留的伪支持仍须正式核验。此论证要求每条启用的必要式确由正向蕴含，未经核实的行只能全留。[preserve、pump_safe](../../lean/Protagonist/Propagation.lean)

初队含每表一次。倒排按所有读取变量建，包括守卫、行内原子、输出变量自身、共享容量、限次与时间联系。要求 rows 中变量均列入 vars，否则现有 dependents 可能漏唤醒。未证精确读集时把整支变量列为依赖，若扩大 revise 的 vars 则须同步扩成全取值行或另设只读倒排，避免误删无关变量。删值后重排所有关联项含自身，无变化只出队。初域列表长 N、表数 M，严格收缩至多 N 次，每次至多入队 M 项，故至多 (N+1)M 次出队，恰给出现有 [propagate](../../lean/Protagonist/Propagation.lean) 的燃料界。空队时若某表仍能删，则其末次检查后有读值变化而未再检查，与入队矛盾。各过滤对域包含单调，任一下方共同不动点经每次过滤仍在其下，故所得为初域下最大共同不动点，不保证全局可满足。暂停须另存队列，现有 pump 在零燃料只返回 Branch。新增备选可能恢复支持，须从未删初域重建，不能只在旧收缩域加表。

## 4 从原域到每次暂停

**有界引理。** 对已合法到达的前缀 p、态 s，定义 B(p,d) 为所有长度至多 d 的合法后缀 u，使 pu 投影恰为 H。先验初见已核。若 fits 假，由 [visible_step、group_step](../../lean/Protagonist/Observation.lean) 后继只追加，B 为空。否则取 exactView 时的空后缀，再在 d 正时逐原标签出现位置 l 并入 l 接 B(pl,d−1)。证明为按后缀为空或唯一首步分解，反向按成功边拼接。零深仍检查本点，命中仍递归。按位置作有序拼接即 [forest false](../../lean/Protagonist/History.lean)。[forest_complete、forest_total](../../lean/Protagonist/HistoryProof.lean) 分别涉及证人与可达性，快速版完整性另需 PlacementLaw。没有该前提只用快速页作可靠补充，绝不据此划掉 U。新传播只按第 3 节删无支持分支。

**可靠性。** P、F 对实际 compress 后重新解析的 w，U 对原 w，均须走 [begin?](../../lean/Protagonist/Search.lean)。解析无定义或制作非法无证人，初始化错误上抛。P 的首中沿合法标签且 exactView 成立，F、U 用有界引理和 [labels_legal](../../lean/Protagonist/HistoryProof.lean)。A 仅接受同初见下有根的旧 Hit，再从完整旧态查新目标。由第 1、2 节还原，四路每个成功发布的内部 Hit 均解为 E 成员。[Schedule](../../lean/Protagonist/Schedule.lean)

**完备地址。** 任取 (w,h)∈E，置 d=|h|。由 [writing_surj](../../lean/Protagonist/Writing.lean) 取 L,c 使 writing L c=w。令 J(x,y)=tri(x+y)+y，按 [fair 与 universal](../../lean/Protagonist/Schedule.lean)，在 turn=3J(J(L,d),c)+2，外地址为 (J(L,d),c)，内地址为 (L,d)。该页不要求 w 能从制作排序生成。沿 h 的每个前缀 fits 都真，真实行不被删，逐个选择实际标签出现位置，到深度零解出 h。即使先前已见同键，仍要保存此票。该论证覆盖无界文字、自然数与所有别名，无须统一深度界。[原域](solution-space.md)

**暂停等式。** 固定版本，设 V 是已提交的内部证人，D 是未交付的已核实槽，R 是活动票剩余子树和所有未来 U 地址的数学证人并集，另计尚未处理的其他来源所能交付的真证人。则

> V ∪ D ∪ R = E。

初始由地址构造成立。领页只把未来任务换成根。分裂用有界引理把父工作换成本点和未访子槽。剪除部分对 E 贡献为空。命中移入 D，交付从 D 移入 V。缓存命中按第 2 节逐槽替换，等待者仍持有未交付票。P 首中后未访兄弟不在首中合同内，其覆盖责任始终由 U 保持。暂停原样保存，失败退到上个已提交断面。以上逐操作归纳给出等式。集合等式本身不保证重数，另保持每个已领有序槽恰处于未领、在算、已填或已消费之一，父指针和下标不变，填槽只从在算转一次，消费按下标推进。故重复请求可读同一值而不串位。[现行整页覆盖](../../lean/Protagonist/Fairness.lean)

**进展与公平。** 选单线程顺序领页，页内深度优先。纯项首次请求建唯一所有者，完成前重访挂接返回槽，不抢占所有者。只缓存非递归叶调用，或以余深严格下降的同类子树。依赖按父聚合、子聚合到叶下降，同深不同操作只许单向调用，传播队列由所有者局部迭代，禁止反向等待。若出现同栈回指则违反构造，报告错误。每个有限页的标签域有限，余深归纳给出有限节点，每节点有限传播，叶求值终止为前提。故所有者最终填完，有限等待槽可按序消费。已完成有效项保留到版本失效，避免驱逐后重复展开。释放中间帧前保存可恢复的票与已填槽，丢失缓存重建虽可保语义，却不能声称只展开一次。[工作约束](../../openspec/changes/deduplicate-joint-rule-search/specs/joint-inference-reuse/spec.md)

每个正 work 消耗有限个推进单位，每单位完成一页或推进至少一个尚未执行的有限帧操作，恢复不重置游标。有限 prior 逐一消耗，此后每三页一次 U。任一指定 turn 前仅有限页，各页耗有限操作，因此固定版本不断成功 more 必抵达该地址。现行单位是整页，细分时需保留原页提交顺序。此证明不保证墙钟时间、有限内存、无限换版下公平或全域搜索结束。[advance、accept](../../lean/Protagonist/Schedule.lean) · [现有公平性](../../lean/Protagonist/Fairness.lean)

故持续运行的 V 并集双向等于 E。按 [剧本判同](script-key.md) 映射 (w,h) 到 D(w) 的类，每一像有对应合法路径，每个原定义中的类有原串及路径，恰得 S。再依 [gameKey](../../lean/Protagonist/GameKey.lean) 忽略标题和逐事件秘密说明，保留公开说明、附参与限度，得适用域 Q。按 [additions、wire](../../lean/Protagonist/Schedule.lean) 首次输出该键及脱敏候选，其后出现已有先前输出作证。公开键不可逆，回查必须通过内部 Hit 列中的原串和日志，不可从脱敏候选补秘密。

## 5 追加、回查和失效

对扩展 K，令 F 为已证旧前沿的 (w,p) 集。定义 Ext(F,K) 只从每个原态沿任意有限合法后缀延伸，含空尾，再精确核 K。则

> Ext(F,K)=E(K) 当且仅当每个 (w,h)∈E(K) 都存在 i≤|h|，使 (w,h[:i])∈F。

充分性由切开再接回，必要性由任一还原链读出前缀长度。F 若取 E(H)，这要求同一历史各席消息及组串共同在一个整步后等于 H，不同历史的 i 可不同。即使 F 完整，也要公平覆盖所有尾长。仅凭各列前缀无法得证，例如某一步同时给两席各一消息，从空列到两列各一，旧向量只取第一席一条，没有共同切点。这是投影逻辑反例，不声称该旧记录在特定局可达。三席同时组 (1,1,0) 与先后两组 (1,0,0)、(0,1,0) 也不互为前缀。[共同切点](joint-increment.md) · [选择关系](../architecture/decisions/019-choice-order.md)

[extendsOld](../../lean/Protagonist/Input.lean) 核受众、初见、席序、消息及组列前缀。[handle](../../lean/Protagonist/Protocol.lean) 另核版本及 recorded。auto 仅记录时旧查询未推进，temporary 返回旧内存，[阶段标记](../../lean/Protagonist/Boundary.lean) 本身不证明切点。实际 [continueAt](../../lean/Protagonist/Schedule.lean) 仅取 saved 和 budget 0，故不能单独作完整递推。缺切点证明、旧解释不全或尾长不足时从满足同一定理的更早完整前沿补查，否则重启全域 U。新版本重置已发布键、匹配、剪除、排序、队列、深度完成和正负结论。旧目标多出的消息可恰为新目标，旧失败也须重查。仅保留同隔离域且键不变的纯步。权限、规则或表示改变时隔离重建。由第 4 节新地址构造，补查与从头查询逐历史相等。

[协议](../../lean/Protagonist/Protocol.lean) 的 invalid、outOfScope、failed 不得作空解。只在有全域反证时 contradiction，例如[三席初见冲突与 LL 字母冲突](../../lean/Protagonist/Input.lean)。求值错误不填空槽，整批不提交，恢复旧游标。持续故障不满足成功续算前提，空批和超时均不能报无解。

## 6 证明边界

本文证明上述构造，尚无新 Lean 全称定理、各调用点实参核验、独立反例签核和性能复验。附表为现有逐键推导的关联索引，核对来源 ID、标题与锚点不能证明每一子句及其最小读集。尤其需逐行复核未知抽象、正向蕴含、PlacementLaw、冲突判据和新游标的实际编码。未闭合前不得把新增关系用于删除或启用优化。[分层任务](../../openspec/changes/deduplicate-joint-rule-search/tasks.md)

## 附表　逐键反查

每行第一列链接同号直接条件、间接链与停止界，第二列链接事实记录。第三列为原行显式引用，缺标时回查原行。第四列是首次可建的基础关系，具体效果按第 3 节守卫到达才检查。[正向常量](../../lean/Rules/Constants.lean) · [共式](joint-rule-pruning.md)

|分表行|原件|共式|首查|
|---|---|---|---|
|[FS.R1](rule-FS.md#R1)|[复仇的火种](../../facts/data/rules/1f8cc331344933ed.json)|C T|槽与附参|
|[FS.R2](rule-FS.md#R2)|[守护此地](../../facts/data/rules/4cc469da25752c53.json)|C T|槽与附参|
|[FS.R3](rule-FS.md#R3)|[谋杀计划](../../facts/data/rules/4ccfefbd4e7a33e6.json)|C A|槽与附参|
|[FS.R4](rule-FS.md#R4)|[开膛者的魔影](../../facts/data/rules/0b496a30dc97c633.json)|C A|槽与附参|
|[FS.R5](rule-FS.md#R5)|[最黑暗的剧本](../../facts/data/rules/4c4962bd490123e1.json)|C A|槽与附参|
|[FS.R6](rule-FS.md#R6)|[流言四起](../../facts/data/rules/8ff617a0561ece90.json)|C A|槽与附参|
|[FS.I1](rule-FS.md#I1)|[主谋](../../facts/data/identities/c6319a0ee0d7bd24.json)|A P|制作面与特性|
|[FS.I2](rule-FS.md#I2)|[亲友](../../facts/data/identities/9ecec918665d0a52.json)|A T|制作面与特性|
|[FS.I3](rule-FS.md#I3)|[传谣人](../../facts/data/identities/f16898d92f630937.json)|A C|制作面与特性|
|[FS.I4](rule-FS.md#I4)|[关键人物](../../facts/data/identities/6c08652dd90fb178.json)|A T|制作面与特性|
|[FS.I5](rule-FS.md#I5)|[暴徒](../../facts/data/identities/7024076fc96e0d67.json)|C A|制作面与特性|
|[FS.I6](rule-FS.md#I6)|[杀人狂](../../facts/data/identities/d19696a77038945c.json)|A T|制作面与特性|
|[FS.I7](rule-FS.md#I7)|[杀手](../../facts/data/identities/296d30313dbefc81.json)|A T|制作面与特性|
|[FS.I8](rule-FS.md#I8)|[邪教徒](../../facts/data/identities/3bf992a5c24af1cf.json)|P A|制作面与特性|
|[FS.E1](rule-FS.md#E1)|[不安扩散](../../facts/data/incidents/1473b245cbff67ed.json)|E T|日期与入口|
|[FS.E2](rule-FS.md#E2)|[医院事故](../../facts/data/incidents/af069c3bf2314730.json)|E T|日期与入口|
|[FS.E3](rule-FS.md#E3)|[失踪](../../facts/data/incidents/70aa0732e00330dc.json)|E P|日期与入口|
|[FS.E4](rule-FS.md#E4)|[散播](../../facts/data/incidents/4cfb82cf5d3cab39.json)|E A|日期与入口|
|[FS.E5](rule-FS.md#E5)|[自杀](../../facts/data/incidents/6853b746c3aeac18.json)|E T|日期与入口|
|[FS.E6](rule-FS.md#E6)|[谋杀](../../facts/data/incidents/f8137730190bf2bb.json)|E T|日期与入口|
|[FS.E7](rule-FS.md#E7)|[远距离杀人](../../facts/data/incidents/d4a0549ba1902ffe.json)|E T|日期与入口|
|[BTX.R1](rule-BTX.md#R1)|[和我签订契约吧！](../../facts/data/rules/f5311165dde3b452.json)|C T|槽与附参|
|[BTX.R2](rule-BTX.md#R2)|[巨大定时炸弹X](../../facts/data/rules/6f8edd5a6f96688b.json)|C T|槽与附参|
|[BTX.R3](rule-BTX.md#R3)|[改变未来](../../facts/data/rules/2771159334630d3b.json)|E T|槽与附参|
|[BTX.R4](rule-BTX.md#R4)|[被封印的邪灵](../../facts/data/rules/13deb6e5725d7cbf.json)|C T|槽与附参|
|[BTX.R5](rule-BTX.md#R5)|[谋杀计划](../../facts/data/rules/136dd14d0de11e0f.json)|C A|槽与附参|
|[BTX.R6](rule-BTX.md#R6)|[因果线](../../facts/data/rules/9d51f3526f0e04db.json)|C T|槽与附参|
|[BTX.R7](rule-BTX.md#R7)|[好友圈](../../facts/data/rules/cdf29a749f513669.json)|C A|槽与附参|
|[BTX.R8](rule-BTX.md#R8)|[妄想扩大病毒](../../facts/data/rules/081aa327f8b5d970.json)|A T|槽与附参|
|[BTX.R9](rule-BTX.md#R9)|[恋爱风景线](../../facts/data/rules/2ec6053237385cf9.json)|C A|槽与附参|
|[BTX.R10](rule-BTX.md#R10)|[未知因子Χ](../../facts/data/rules/e8b229f97a02039a.json)|C A|槽与附参|
|[BTX.R11](rule-BTX.md#R11)|[流言四起](../../facts/data/rules/5dfad689bca7fed4.json)|C A|槽与附参|
|[BTX.R12](rule-BTX.md#R12)|[潜伏的杀人狂](../../facts/data/rules/6024eb416ca1ad89.json)|C A|槽与附参|
|[BTX.I1](rule-BTX.md#I1)|[不安定因子](../../facts/data/identities/f3453478ef863e73.json)|A T|制作面与特性|
|[BTX.I2](rule-BTX.md#I2)|[主谋](../../facts/data/identities/9476024c27bf57f6.json)|A P|制作面与特性|
|[BTX.I3](rule-BTX.md#I3)|[亲友](../../facts/data/identities/cf76a8767153fd13.json)|A T|制作面与特性|
|[BTX.I4](rule-BTX.md#I4)|[传谣人](../../facts/data/identities/27cc906490dd3178.json)|A C|制作面与特性|
|[BTX.I5](rule-BTX.md#I5)|[关键人物](../../facts/data/identities/f1c5656abe730cbb.json)|A T|制作面与特性|
|[BTX.I6](rule-BTX.md#I6)|[心上人](../../facts/data/identities/074458611582a4ff.json)|A T|制作面与特性|
|[BTX.I7](rule-BTX.md#I7)|[时间旅者](../../facts/data/identities/34ab981ff12c746a.json)|P A T|制作面与特性|
|[BTX.I8](rule-BTX.md#I8)|[杀人狂](../../facts/data/identities/fb09f2ef11754876.json)|A T|制作面与特性|
|[BTX.I9](rule-BTX.md#I9)|[杀手](../../facts/data/identities/b942a9c5a836090e.json)|A T|制作面与特性|
|[BTX.I10](rule-BTX.md#I10)|[求爱者](../../facts/data/identities/1337573434379ef9.json)|A T|制作面与特性|
|[BTX.I11](rule-BTX.md#I11)|[邪教徒](../../facts/data/identities/d68399117069fd1c.json)|P A|制作面与特性|
|[BTX.I12](rule-BTX.md#I12)|[魔女](../../facts/data/identities/e5a629e8624e1bb4.json)|C A|制作面与特性|
|[BTX.E1](rule-BTX.md#E1)|[不安扩散](../../facts/data/incidents/72ab7658e70f3652.json)|E A|日期与入口|
|[BTX.E2](rule-BTX.md#E2)|[医院事故](../../facts/data/incidents/62be423c7130d75f.json)|E T|日期与入口|
|[BTX.E3](rule-BTX.md#E3)|[失踪](../../facts/data/incidents/9878a9b77a58791d.json)|E P|日期与入口|
|[BTX.E4](rule-BTX.md#E4)|[散播](../../facts/data/incidents/831c2100a39d727b.json)|E A|日期与入口|
|[BTX.E5](rule-BTX.md#E5)|[自杀](../../facts/data/incidents/2c8e02c971cdc513.json)|E T|日期与入口|
|[BTX.E6](rule-BTX.md#E6)|[蝴蝶效应](../../facts/data/incidents/ff147a9704d53ca6.json)|E T|日期与入口|
|[BTX.E7](rule-BTX.md#E7)|[谋杀](../../facts/data/incidents/d8b502473732b504.json)|E T|日期与入口|
|[BTX.E8](rule-BTX.md#E8)|[远距离杀人](../../facts/data/incidents/77c898b85bb3890a.json)|E T|日期与入口|
|[BTX.E9](rule-BTX.md#E9)|[邪气污染](../../facts/data/incidents/ecc3824a2e25ff40.json)|E T|日期与入口|
|[BTX+.R1](rule-BTX+.md#R1)|[和我签订契约吧！](../../facts/data/rules/e038ac0d23455068.json)|C T|槽与附参|
|[BTX+.R2](rule-BTX+.md#R2)|[巨大定时炸弹X](../../facts/data/rules/a391d5cc115fc6d0.json)|C T|槽与附参|
|[BTX+.R3](rule-BTX+.md#R3)|[改变未来](../../facts/data/rules/e4a0cd0aa63564f7.json)|E T|槽与附参|
|[BTX+.R4](rule-BTX+.md#R4)|[被封印的邪灵](../../facts/data/rules/4fc1ee2ae6e0bc6e.json)|C T|槽与附参|
|[BTX+.R5](rule-BTX+.md#R5)|[谋杀计划](../../facts/data/rules/da7d1a7118b09ed0.json)|C A|槽与附参|
|[BTX+.R6](rule-BTX+.md#R6)|[因果线](../../facts/data/rules/adf6481d28708fc1.json)|C T|槽与附参|
|[BTX+.R7](rule-BTX+.md#R7)|[好友圈](../../facts/data/rules/90440298bbfe3e21.json)|C A|槽与附参|
|[BTX+.R8](rule-BTX+.md#R8)|[妄想扩大病毒](../../facts/data/rules/de77c1ff90d2fa65.json)|A T|槽与附参|
|[BTX+.R9](rule-BTX+.md#R9)|[恋爱风景线](../../facts/data/rules/80bdcbdda04cf9e2.json)|C A|槽与附参|
|[BTX+.R10](rule-BTX+.md#R10)|[未知因子Χ](../../facts/data/rules/d5c393471abeb236.json)|C A|槽与附参|
|[BTX+.R11](rule-BTX+.md#R11)|[流言四起](../../facts/data/rules/4a49fba00763a8a2.json)|C A|槽与附参|
|[BTX+.R12](rule-BTX+.md#R12)|[潜伏的杀人狂](../../facts/data/rules/daa43e78c1a95227.json)|C A|槽与附参|
|[BTX+.R13](rule-BTX+.md#R13)|[超越世界线](../../facts/data/rules/f0c01c3f2c727c84.json)|C P T|槽与附参|
|[BTX+.I1](rule-BTX+.md#I1)|[不安定因子](../../facts/data/identities/ab1a47c1d35dd210.json)|A T|制作面与特性|
|[BTX+.I2](rule-BTX+.md#I2)|[主谋](../../facts/data/identities/10087deae6274724.json)|A P|制作面与特性|
|[BTX+.I3](rule-BTX+.md#I3)|[亲友](../../facts/data/identities/23e5b9bdb2ad9a73.json)|A T|制作面与特性|
|[BTX+.I4](rule-BTX+.md#I4)|[传谣人](../../facts/data/identities/34e4215b6c09cfc2.json)|A C|制作面与特性|
|[BTX+.I5](rule-BTX+.md#I5)|[关键人物](../../facts/data/identities/b21541202f90487d.json)|A T|制作面与特性|
|[BTX+.I6](rule-BTX+.md#I6)|[因果残片](../../facts/data/identities/4b7f3ee2d44d796b.json)|C P T|制作面与特性|
|[BTX+.I7](rule-BTX+.md#I7)|[心上人](../../facts/data/identities/c8545438a1288946.json)|A T|制作面与特性|
|[BTX+.I8](rule-BTX+.md#I8)|[时间旅者](../../facts/data/identities/774ead0e5d138a56.json)|P A T|制作面与特性|
|[BTX+.I9](rule-BTX+.md#I9)|[杀人狂](../../facts/data/identities/6e1b95b7f3a349e5.json)|A T|制作面与特性|
|[BTX+.I10](rule-BTX+.md#I10)|[杀手](../../facts/data/identities/3d7bcae187f83e7a.json)|A T|制作面与特性|
|[BTX+.I11](rule-BTX+.md#I11)|[求爱者](../../facts/data/identities/dc1f1c12d7f47358.json)|A T|制作面与特性|
|[BTX+.I12](rule-BTX+.md#I12)|[邪教徒](../../facts/data/identities/95eb49fdfbe8cfab.json)|P A|制作面与特性|
|[BTX+.I13](rule-BTX+.md#I13)|[魔女](../../facts/data/identities/cf7c2938ddfb7cff.json)|C A|制作面与特性|
|[BTX+.E1](rule-BTX+.md#E1)|[不安扩散](../../facts/data/incidents/d07826342d95e217.json)|E A|日期与入口|
|[BTX+.E2](rule-BTX+.md#E2)|[医院事故](../../facts/data/incidents/dec2d2c1dd0b0810.json)|E T|日期与入口|
|[BTX+.E3](rule-BTX+.md#E3)|[失踪](../../facts/data/incidents/821d092bfff09c7a.json)|E P|日期与入口|
|[BTX+.E4](rule-BTX+.md#E4)|[希望之光](../../facts/data/incidents/2f7aa848dae6c6b5.json)|E O|日期与入口|
|[BTX+.E5](rule-BTX+.md#E5)|[散播](../../facts/data/incidents/3d8c50280bfaa76a.json)|E A|日期与入口|
|[BTX+.E6](rule-BTX+.md#E6)|[绝望之暗](../../facts/data/incidents/9221c1d440afd0a9.json)|E A|日期与入口|
|[BTX+.E7](rule-BTX+.md#E7)|[自杀](../../facts/data/incidents/1c068a5c658eeec9.json)|E T|日期与入口|
|[BTX+.E8](rule-BTX+.md#E8)|[蝴蝶效应](../../facts/data/incidents/50f106f8cf855673.json)|E T|日期与入口|
|[BTX+.E9](rule-BTX+.md#E9)|[谋杀](../../facts/data/incidents/3456cf85502d79f2.json)|E T|日期与入口|
|[BTX+.E10](rule-BTX+.md#E10)|[远距离杀人](../../facts/data/incidents/091df516f4a24856.json)|E T|日期与入口|
|[BTX+.E11](rule-BTX+.md#E11)|[邪气污染](../../facts/data/incidents/6a57765b6eaeaa35.json)|E T|日期与入口|
|[MZ.R1](rule-MZ.md#R1)|[因果之绊](../../facts/data/rules/85cd4ae0cb50a43c.json)|C A T|槽与附参|
|[MZ.R2](rule-MZ.md#R2)|[男子汉的战争](../../facts/data/rules/23681dbbc0d74bd0.json)|C T|槽与附参|
|[MZ.R3](rule-MZ.md#R3)|[绝密报告](../../facts/data/rules/3be1e81e541b5b1b.json)|C O T|槽与附参|
|[MZ.R4](rule-MZ.md#R4)|[被封印的邪灵](../../facts/data/rules/661137ca12ebb1cd.json)|C P T|槽与附参|
|[MZ.R5](rule-MZ.md#R5)|[魔爪渐进](../../facts/data/rules/703a9895df30f6ad.json)|C A|槽与附参|
|[MZ.R6](rule-MZ.md#R6)|[X异因子](../../facts/data/rules/a12a1f7465e825a4.json)|C A T|槽与附参|
|[MZ.R7](rule-MZ.md#R7)|[心无灵犀](../../facts/data/rules/b201907adcd47321.json)|C P|槽与附参|
|[MZ.R8](rule-MZ.md#R8)|[死亡真人秀](../../facts/data/rules/6de4ab965e4cb4e8.json)|C T|槽与附参|
|[MZ.R9](rule-MZ.md#R9)|[灭亡讴歌](../../facts/data/rules/ec0c0533bdb22562.json)|C E|槽与附参|
|[MZ.R10](rule-MZ.md#R10)|[爱与恨的螺旋](../../facts/data/rules/e3393d15260b35a7.json)|C E T|槽与附参|
|[MZ.R11](rule-MZ.md#R11)|[诸神之骰](../../facts/data/rules/0e3ba4b6e83f9b3d.json)|C A T|槽与附参|
|[MZ.R12](rule-MZ.md#R12)|[魔女的茶会](../../facts/data/rules/237a82081dc7f5f1.json)|C A|槽与附参|
|[MZ.I1](rule-MZ.md#I1)|[不安定因子](../../facts/data/identities/64d1375d51cbb697.json)|A P T|制作面与特性|
|[MZ.I2](rule-MZ.md#I2)|[主谋](../../facts/data/identities/1f8f91e561eb9c40.json)|A T|制作面与特性|
|[MZ.I3](rule-MZ.md#I3)|[亲友](../../facts/data/identities/2bb016fc92495227.json)|A O T|制作面与特性|
|[MZ.I4](rule-MZ.md#I4)|[传谣人](../../facts/data/identities/bf47ab9db31f15ff.json)|C A E|制作面与特性|
|[MZ.I5](rule-MZ.md#I5)|[关键人物](../../facts/data/identities/15d9a431cc0f9f8d.json)|A O T|制作面与特性|
|[MZ.I6](rule-MZ.md#I6)|[强迫症](../../facts/data/identities/1ebad096c49899d7.json)|C A E|制作面与特性|
|[MZ.I7](rule-MZ.md#I7)|[忍者](../../facts/data/identities/5d99af9d402eb707.json)|A O T|制作面与特性|
|[MZ.I8](rule-MZ.md#I8)|[杀人狂](../../facts/data/identities/ebfe2f019746c886.json)|A T|制作面与特性|
|[MZ.I9](rule-MZ.md#I9)|[永生者](../../facts/data/identities/6659cc9fa7c65670.json)|C A|制作面与特性|
|[MZ.I10](rule-MZ.md#I10)|[邪教徒](../../facts/data/identities/37c888fa1091c6f1.json)|P A|制作面与特性|
|[MZ.I11](rule-MZ.md#I11)|[预言家](../../facts/data/identities/15bc81986082afe6.json)|P E|制作面与特性|
|[MZ.I12](rule-MZ.md#I12)|[魔女](../../facts/data/identities/c6580ef3496aa105.json)|C A|制作面与特性|
|[MZ.I13](rule-MZ.md#I13)|[魔术师](../../facts/data/identities/1e2949df8189f730.json)|A P T|制作面与特性|
|[MZ.E1](rule-MZ.md#E1)|[不安扩散](../../facts/data/incidents/1a35e61dc0de21c9.json)|E A|日期与入口|
|[MZ.E2](rule-MZ.md#E2)|[伪装自杀](../../facts/data/incidents/e5081a27c6910110.json)|E P T|日期与入口|
|[MZ.E3](rule-MZ.md#E3)|[伪造事件](../../facts/data/incidents/5b5a4b8cdb15bad6.json)|C E T|日期与入口|
|[MZ.E4](rule-MZ.md#E4)|[医院事故](../../facts/data/incidents/d74f5036f197f4ed.json)|E T|日期与入口|
|[MZ.E5](rule-MZ.md#E5)|[失踪](../../facts/data/incidents/e87d0f4a6ecb46d8.json)|E P|日期与入口|
|[MZ.E6](rule-MZ.md#E6)|[暴乱](../../facts/data/incidents/5bb8040ce316b341.json)|E T|日期与入口|
|[MZ.E7](rule-MZ.md#E7)|[破局](../../facts/data/incidents/530d9ad9c664dfff.json)|E O|日期与入口|
|[MZ.E8](rule-MZ.md#E8)|[自杀](../../facts/data/incidents/5d905dffe3efb4e4.json)|C E|日期与入口|
|[MZ.E9](rule-MZ.md#E9)|[自白](../../facts/data/incidents/3d6f943081f83f1c.json)|E O|日期与入口|
|[MZ.E10](rule-MZ.md#E10)|[连续杀人](../../facts/data/incidents/179eec1a5f227f3e.json)|C E|日期与入口|
|[MZ.E11](rule-MZ.md#E11)|[阴谋活动](../../facts/data/incidents/87585683d033f2fe.json)|E P|日期与入口|
|[MC.R1](rule-MC.md#R1)|[事件交织的罗网](../../facts/data/rules/722a764ccc6daf5d.json)|C T|槽与附参|
|[MC.R2](rule-MC.md#R2)|[命悬一线的计划](../../facts/data/rules/01f4d7846771ef33.json)|C T|槽与附参|
|[MC.R3](rule-MC.md#R3)|[士的宁毒液](../../facts/data/rules/ced481ab39b4921d.json)|C E|槽与附参|
|[MC.R4](rule-MC.md#R4)|[谋杀计划](../../facts/data/rules/20b58d97912e0968.json)|C A|槽与附参|
|[MC.R5](rule-MC.md#R5)|[黑暗学园](../../facts/data/rules/0d050097fcfe40b4.json)|C T|槽与附参|
|[MC.R6](rule-MC.md#R6)|[双子的诡计](../../facts/data/rules/138d8af3ee79f9e4.json)|C E|槽与附参|
|[MC.R7](rule-MC.md#R7)|[愚者之舞](../../facts/data/rules/6bc8b8f8f8d68b6c.json)|C A|槽与附参|
|[MC.R8](rule-MC.md#R8)|[我是名侦探](../../facts/data/rules/354006b3ab37f6b0.json)|C E|槽与附参|
|[MC.R9](rule-MC.md#R9)|[潜伏的杀人狂](../../facts/data/rules/014a877a1ac1217e.json)|C T|槽与附参|
|[MC.R10](rule-MC.md#R10)|[火药的味道](../../facts/data/rules/700a32b3b21832f7.json)|C T|槽与附参|
|[MC.R11](rule-MC.md#R11)|[绝对意志](../../facts/data/rules/f9dd150b8ea33b9d.json)|C E|槽与附参|
|[MC.R12](rule-MC.md#R12)|[隔离病房惊魂记](../../facts/data/rules/ece7809e263a8dd8.json)|C T|槽与附参|
|[MC.I1](rule-MC.md#I1)|[主谋](../../facts/data/identities/595eafa47fe372da.json)|A E|制作面与特性|
|[MC.I2](rule-MC.md#I2)|[亲友](../../facts/data/identities/33bd6eea0ce2e53e.json)|A T|制作面与特性|
|[MC.I3](rule-MC.md#I3)|[传谣人](../../facts/data/identities/4db060551bc05f62.json)|C A E|制作面与特性|
|[MC.I4](rule-MC.md#I4)|[侦探](../../facts/data/identities/bc7692b7337b7e19.json)|C A E|制作面与特性|
|[MC.I5](rule-MC.md#I5)|[偏执狂](../../facts/data/identities/e618ff4cac7aa2ca.json)|A E|制作面与特性|
|[MC.I6](rule-MC.md#I6)|[关键人物](../../facts/data/identities/15b00563ea9ae894.json)|A O T|制作面与特性|
|[MC.I7](rule-MC.md#I7)|[双胞胎](../../facts/data/identities/ab1877d31b33fa8e.json)|C E P|制作面与特性|
|[MC.I8](rule-MC.md#I8)|[强迫症](../../facts/data/identities/c1b018cb45a6b76b.json)|C A E|制作面与特性|
|[MC.I9](rule-MC.md#I9)|[心理医生](../../facts/data/identities/f3bd5f8708b97bff.json)|A T|制作面与特性|
|[MC.I10](rule-MC.md#I10)|[愚者](../../facts/data/identities/0e9089dadbdd7c93.json)|C E T|制作面与特性|
|[MC.I11](rule-MC.md#I11)|[投毒者](../../facts/data/identities/c5a635931e04ebaf.json)|A T|制作面与特性|
|[MC.I12](rule-MC.md#I12)|[杀人狂](../../facts/data/identities/d2c0d777872bb9fa.json)|A T|制作面与特性|
|[MC.I13](rule-MC.md#I13)|[杀手](../../facts/data/identities/66374b7483d4bdef.json)|A T|制作面与特性|
|[MC.E1](rule-MC.md#E1)|[不安扩散](../../facts/data/incidents/96d7c5504747f617.json)|E A|日期与入口|
|[MC.E2](rule-MC.md#E2)|[伪装自杀](../../facts/data/incidents/7b851b59a0d20c82.json)|E P|日期与入口|
|[MC.E3](rule-MC.md#E3)|[前兆](../../facts/data/incidents/31c8a9f2f319990c.json)|E A|日期与入口|
|[MC.E4](rule-MC.md#E4)|[医院事故](../../facts/data/incidents/e1f440ad5c47275f.json)|E T|日期与入口|
|[MC.E5](rule-MC.md#E5)|[可疑信件](../../facts/data/incidents/af0d02a742d2b45b.json)|E P T|日期与入口|
|[MC.E6](rule-MC.md#E6)|[封锁](../../facts/data/incidents/078920f0c35260d2.json)|E P T|日期与入口|
|[MC.E7](rule-MC.md#E7)|[恐怖袭击](../../facts/data/incidents/93fa6a2b4addbba2.json)|E T|日期与入口|
|[MC.E8](rule-MC.md#E8)|[猎奇杀人](../../facts/data/incidents/b131d70dc5ced968.json)|E T|日期与入口|
|[MC.E9](rule-MC.md#E9)|[自杀](../../facts/data/incidents/449994c5aea4a055.json)|E A|日期与入口|
|[MC.E10](rule-MC.md#E10)|[连续杀人](../../facts/data/incidents/e052e00ebd4de687.json)|C E|日期与入口|
|[MC.E11](rule-MC.md#E11)|[银色子弹](../../facts/data/incidents/aad4c3acbd89dc8d.json)|E O T|日期与入口|
|[HSA.R1](rule-HSA.md#R1)|[古墓活尸](../../facts/data/rules/3c9c6487b3400eca.json)|C A E|槽与附参|
|[HSA.R2](rule-HSA.md#R2)|[月夜凶兽](../../facts/data/rules/2747b8874d11f53e.json)|C P E|槽与附参|
|[HSA.R3](rule-HSA.md#R3)|[被诅咒的土地](../../facts/data/rules/abcb39b33989d430.json)|C A T|槽与附参|
|[HSA.R4](rule-HSA.md#R4)|[雾中夜惊梦](../../facts/data/rules/bb09380573cf9f20.json)|C A T|槽与附参|
|[HSA.R5](rule-HSA.md#R5)|[高贵的血族](../../facts/data/rules/051fae99eb631f36.json)|C A|槽与附参|
|[HSA.R6](rule-HSA.md#R6)|[不听劝的人](../../facts/data/rules/be0e4a29dde10659.json)|C A|槽与附参|
|[HSA.R7](rule-HSA.md#R7)|[少女大危机](../../facts/data/rules/1c5b907b67675a2b.json)|C A|槽与附参|
|[HSA.R8](rule-HSA.md#R8)|[心慌派对](../../facts/data/rules/e4ddf95a3f9c20a0.json)|C A|槽与附参|
|[HSA.R9](rule-HSA.md#R9)|[怪物们的阴谋](../../facts/data/rules/c54e42173d3b25d1.json)|C A T|槽与附参|
|[HSA.R10](rule-HSA.md#R10)|[恋爱风景线](../../facts/data/rules/45321bcc4f69180f.json)|C A|槽与附参|
|[HSA.R11](rule-HSA.md#R11)|[恐慌与妄想](../../facts/data/rules/5f97a666e019e613.json)|C A|槽与附参|
|[HSA.R12](rule-HSA.md#R12)|[魔女遗咒](../../facts/data/rules/bff7b9c362398fb9.json)|C A T|槽与附参|
|[HSA.I1](rule-HSA.md#I1)|[丧尸](../../facts/data/identities/8178e701be778aba.json)|C A T|制作面与特性|
|[HSA.I2](rule-HSA.md#I2)|[传谣人](../../facts/data/identities/120bfedd8751fe87.json)|C A E|制作面与特性|
|[HSA.I3](rule-HSA.md#I3)|[关键人物](../../facts/data/identities/ccf044bc55274c1b.json)|A O T|制作面与特性|
|[HSA.I4](rule-HSA.md#I4)|[吸血鬼](../../facts/data/identities/995352e45ad86fd5.json)|C A T|制作面与特性|
|[HSA.I5](rule-HSA.md#I5)|[心上人](../../facts/data/identities/11fe8ae6866fc77e.json)|A T|制作面与特性|
|[HSA.I6](rule-HSA.md#I6)|[杀人狂](../../facts/data/identities/19f7c8c961d88672.json)|A T|制作面与特性|
|[HSA.I7](rule-HSA.md#I7)|[梦魇](../../facts/data/identities/9156abc37041e638.json)|A T|制作面与特性|
|[HSA.I8](rule-HSA.md#I8)|[求爱者](../../facts/data/identities/f9298ae5b7b7a0bb.json)|A T|制作面与特性|
|[HSA.I9](rule-HSA.md#I9)|[狼人](../../facts/data/identities/dc51de509aec2603.json)|P E T|制作面与特性|
|[HSA.I10](rule-HSA.md#I10)|[纸老虎](../../facts/data/identities/717c05dfb419f3c2.json)|A T|制作面与特性|
|[HSA.I11](rule-HSA.md#I11)|[胆小鬼](../../facts/data/identities/ee34aaaaeaf2dfd7.json)|A P|制作面与特性|
|[HSA.I12](rule-HSA.md#I12)|[鬼魂](../../facts/data/identities/42b203e3dcdebbaa.json)|A P|制作面与特性|
|[HSA.I13](rule-HSA.md#I13)|[魔女](../../facts/data/identities/5394a332fa2a9911.json)|C A|制作面与特性|
|[HSA.E1](rule-HSA.md#E1)|[不安扩散](../../facts/data/incidents/a34d1082256d96ac.json)|E A|日期与入口|
|[HSA.E2](rule-HSA.md#E2)|[亵渎杀人](../../facts/data/incidents/4ad09fcaf450629b.json)|E A|日期与入口|
|[HSA.E3](rule-HSA.md#E3)|[失踪](../../facts/data/incidents/9349b96b18beff2b.json)|E P|日期与入口|
|[HSA.E4](rule-HSA.md#E4)|[孤守](../../facts/data/incidents/89c442d63a7fd821.json)|E P O|日期与入口|
|[HSA.E5](rule-HSA.md#E5)|[死者默示录](../../facts/data/incidents/f951bcfe712e6c71.json)|E T|日期与入口|
|[HSA.E6](rule-HSA.md#E6)|[污秽溢出](../../facts/data/incidents/b9a0ea7913498549.json)|E A|日期与入口|
|[HSA.E7](rule-HSA.md#E7)|[疯狂之夜](../../facts/data/incidents/0fda148ecc724379.json)|E T|日期与入口|
|[HSA.E8](rule-HSA.md#E8)|[言灵诅咒](../../facts/data/incidents/5e9461d7ed91a550.json)|E A T|日期与入口|
|[HSA.E9](rule-HSA.md#E9)|[诅咒活化](../../facts/data/incidents/cb784c537b628fd7.json)|E T|日期与入口|
|[HSA.E10](rule-HSA.md#E10)|[送葬](../../facts/data/incidents/e67f4b5c421dc040.json)|E O T|日期与入口|
|[HSA.E11](rule-HSA.md#E11)|[邪气污染](../../facts/data/incidents/ec0c9ce4aba8a133.json)|E T|日期与入口|
|[WM.R1](rule-WM.md#R1)|[外神合唱曲](../../facts/data/rules/825f19cc6864b5ce.json)|C T|槽与附参|
|[WM.R2](rule-WM.md#R2)|[巨大定时炸弹Y](../../facts/data/rules/5037d68864bcaee3.json)|C T|槽与附参|
|[WM.R3](rule-WM.md#R3)|[染血的仪式](../../facts/data/rules/855013a62c19069c.json)|C T|槽与附参|
|[WM.R4](rule-WM.md#R4)|[达贡的福音书](../../facts/data/rules/81a6fafff333cd2a.json)|C P T|槽与附参|
|[WM.R5](rule-WM.md#R5)|[黄衣之王](../../facts/data/rules/1dd60cb9e3c7cbf7.json)|C T|槽与附参|
|[WM.R6](rule-WM.md#R6)|[伊斯之伟大种族](../../facts/data/rules/d1548125354c6074.json)|C A|槽与附参|
|[WM.R7](rule-WM.md#R7)|[抗争者](../../facts/data/rules/3d3febd49294f432.json)|C A|槽与附参|
|[WM.R8](rule-WM.md#R8)|[无貌之神](../../facts/data/rules/489d65c951a22237.json)|C A|槽与附参|
|[WM.R9](rule-WM.md#R9)|[流言四起](../../facts/data/rules/9089efdca22fc819.json)|C A T|槽与附参|
|[WM.R10](rule-WM.md#R10)|[深渊之都的私语](../../facts/data/rules/e6050d8d62682379.json)|C A T|槽与附参|
|[WM.R11](rule-WM.md#R11)|[疯狂的真相](../../facts/data/rules/82a2aaf3c6d55784.json)|C T|槽与附参|
|[WM.R12](rule-WM.md#R12)|[见证恐惧](../../facts/data/rules/e72e87614b0af55a.json)|C A|槽与附参|
|[WM.I1](rule-WM.md#I1)|[传谣人](../../facts/data/identities/87ddbe3d1a86cb5c.json)|C A E|制作面与特性|
|[WM.I2](rule-WM.md#I2)|[偏执狂](../../facts/data/identities/7e7d3d495f6a9e39.json)|C A|制作面与特性|
|[WM.I3](rule-WM.md#I3)|[关键人物](../../facts/data/identities/598b034586fe404d.json)|C A T|制作面与特性|
|[WM.I4](rule-WM.md#I4)|[巫师](../../facts/data/identities/d076d32c50552474.json)|C A O T|制作面与特性|
|[WM.I5](rule-WM.md#I5)|[无面者](../../facts/data/identities/712479caa1fe8f93.json)|C A|制作面与特性|
|[WM.I6](rule-WM.md#I6)|[时间旅者](../../facts/data/identities/0fdf37f6d533f768.json)|C P A T|制作面与特性|
|[WM.I7](rule-WM.md#I7)|[杀人狂](../../facts/data/identities/9124f417c3ea7fed.json)|C A|制作面与特性|
|[WM.I8](rule-WM.md#I8)|[永生者](../../facts/data/identities/a88159f182a6befc.json)|C A|制作面与特性|
|[WM.I9](rule-WM.md#I9)|[深潜者](../../facts/data/identities/bafb13e517e76c77.json)|C A P|制作面与特性|
|[WM.I10](rule-WM.md#I10)|[目击者](../../facts/data/identities/b1f8d99a9e64bd59.json)|C A T|制作面与特性|
|[WM.I11](rule-WM.md#I11)|[祭品](../../facts/data/identities/a757930d06d97350.json)|C A E|制作面与特性|
|[WM.I12](rule-WM.md#I12)|[邪教徒](../../facts/data/identities/1c923de7300e8655.json)|C P|制作面与特性|
|[WM.I13](rule-WM.md#I13)|[魔女](../../facts/data/identities/5f47026667c7a802.json)|C A T|制作面与特性|
|[WM.E1](rule-WM.md#E1)|[不安扩散](../../facts/data/incidents/6e0f6f239a2c2f3c.json)|E A|日期与入口|
|[WM.E2](rule-WM.md#E2)|[医院事故](../../facts/data/incidents/f2cad97689a31015.json)|E T|日期与入口|
|[WM.E3](rule-WM.md#E3)|[发现](../../facts/data/incidents/55291c34be17e47a.json)|E T|日期与入口|
|[WM.E4](rule-WM.md#E4)|[失踪](../../facts/data/incidents/3190cef688901264.json)|E P|日期与入口|
|[WM.E5](rule-WM.md#E5)|[廷达罗斯之嗅](../../facts/data/incidents/a53a44f99a6e5e82.json)|E T|日期与入口|
|[WM.E6](rule-WM.md#E6)|[暴乱](../../facts/data/incidents/38189941423ae337.json)|E T|日期与入口|
|[WM.E7](rule-WM.md#E7)|[灭绝之火](../../facts/data/incidents/2f52abbc953fd963.json)|E T|日期与入口|
|[WM.E8](rule-WM.md#E8)|[疯狂杀人](../../facts/data/incidents/b3f917e458adf5c1.json)|E A|日期与入口|
|[WM.E9](rule-WM.md#E9)|[送葬](../../facts/data/incidents/b3e0d8a13767573f.json)|E O|日期与入口|
|[WM.E10](rule-WM.md#E10)|[邪气污染](../../facts/data/incidents/86b44b4131f32f5a.json)|E P|日期与入口|
|[WM.E11](rule-WM.md#E11)|[集体自杀](../../facts/data/incidents/ac9a42d05391d1f6.json)|E A|日期与入口|
|[AHR.R1](rule-AHR.md#R1)|[次元融合计划](../../facts/data/rules/78449d7217e9ec90.json)|C E T|槽与附参|
|[AHR.R2](rule-AHR.md#R2)|[童话里的杀人鬼](../../facts/data/rules/3bdf5ff75d68adde.json)|C A|槽与附参|
|[AHR.R3](rule-AHR.md#R3)|[虚幻世界](../../facts/data/rules/f4737937e92bc993.json)|C E T|槽与附参|
|[AHR.R4](rule-AHR.md#R4)|[闭锁的未来](../../facts/data/rules/764b0651c9eaeda9.json)|C A T|槽与附参|
|[AHR.R5](rule-AHR.md#R5)|[鹅妈妈神秘故事](../../facts/data/rules/c7ab9c76937efffa.json)|C T|槽与附参|
|[AHR.R6](rule-AHR.md#R6)|[傀儡之线](../../facts/data/rules/f5875ee60194c009.json)|C A|槽与附参|
|[AHR.R7](rule-AHR.md#R7)|[化身博士](../../facts/data/rules/91680c1cf0f5c52e.json)|C A|槽与附参|
|[AHR.R8](rule-AHR.md#R8)|[恶魔吹着笛子来](../../facts/data/rules/6bd74f2965eb790b.json)|C A|槽与附参|
|[AHR.R9](rule-AHR.md#R9)|[爱丽丝梦游仙境](../../facts/data/rules/02b7be6d3d1584ba.json)|C A|槽与附参|
|[AHR.R10](rule-AHR.md#R10)|[空想扩大病毒](../../facts/data/rules/a7a39340423bba4d.json)|C A|槽与附参|
|[AHR.R11](rule-AHR.md#R11)|[超越世界线](../../facts/data/rules/e3142a41fc69414c.json)|C P T|槽与附参|
|[AHR.R12](rule-AHR.md#R12)|[难以言喻的怪物](../../facts/data/rules/005bc9ff95862402.json)|C A T|槽与附参|
|[AHR.I1](rule-AHR.md#I1)|[主谋](../../facts/data/identities/686b776e75b2919a.json)|C A|制作面与特性|
|[AHR.I2](rule-AHR.md#I2)|[传谣人](../../facts/data/identities/336c9402b6a887b1.json)|C A|制作面与特性|
|[AHR.I3](rule-AHR.md#I3)|[关键人物](../../facts/data/identities/1c7e6d8d7dcc642d.json)|C A T|制作面与特性|
|[AHR.I4](rule-AHR.md#I4)|[叙述者](../../facts/data/identities/bd11f022af1d7ac7.json)|C A T|制作面与特性|
|[AHR.I5](rule-AHR.md#I5)|[因果残片](../../facts/data/identities/849f2ee0fb16a45d.json)|C P T|制作面与特性|
|[AHR.I6](rule-AHR.md#I6)|[布道者](../../facts/data/identities/88d16a6c705994a3.json)|C A|制作面与特性|
|[AHR.I7](rule-AHR.md#I7)|[强迫症](../../facts/data/identities/3c80be81f17d7daf.json)|C E|制作面与特性|
|[AHR.I8](rule-AHR.md#I8)|[提线木偶](../../facts/data/identities/cf7981e4727d9660.json)|C A T|制作面与特性|
|[AHR.I9](rule-AHR.md#I9)|[杀人狂](../../facts/data/identities/2017e17baca3519c.json)|C A|制作面与特性|
|[AHR.I10](rule-AHR.md#I10)|[次元旅者](../../facts/data/identities/e5d3dcfefe70f5ac.json)|C P T|制作面与特性|
|[AHR.I11](rule-AHR.md#I11)|[爱丽丝](../../facts/data/identities/c543bf71c343528d.json)|C A T|制作面与特性|
|[AHR.I12](rule-AHR.md#I12)|[童谣](../../facts/data/identities/1e1ed1a606914cc0.json)|C A T|制作面与特性|
|[AHR.I13](rule-AHR.md#I13)|[魔笛手](../../facts/data/identities/9b0007c5b2f0f01d.json)|C A T|制作面与特性|
|[AHR.E1](rule-AHR.md#E1)|[冲动杀人](../../facts/data/incidents/968001edee2005de.json)|E A|日期与入口|
|[AHR.E2](rule-AHR.md#E2)|[医院事故](../../facts/data/incidents/3b0ea24b3b278e58.json)|E T|日期与入口|
|[AHR.E3](rule-AHR.md#E3)|[奇点](../../facts/data/incidents/252c5b08a83132d0.json)|E T|日期与入口|
|[AHR.E4](rule-AHR.md#E4)|[次元断层](../../facts/data/incidents/641152a34f97e014.json)|E T|日期与入口|
|[AHR.E5](rule-AHR.md#E5)|[次元歪曲](../../facts/data/incidents/90032f434a8a48a1.json)|E A|日期与入口|
|[AHR.E6](rule-AHR.md#E6)|[次元转换](../../facts/data/incidents/54dc3a7b79390c8f.json)|E T|日期与入口|
|[AHR.E7](rule-AHR.md#E7)|[空想事件](../../facts/data/incidents/3bcbc2828aa94719.json)|E A|日期与入口|
|[AHR.E8](rule-AHR.md#E8)|[绝望之暗](../../facts/data/incidents/dfa3cb175546fa64.json)|E A|日期与入口|
|[AHR.E9](rule-AHR.md#E9)|[遗失物](../../facts/data/incidents/e039b22845e91187.json)|E P|日期与入口|
|[AHR.E10](rule-AHR.md#E10)|[遗言](../../facts/data/incidents/261b1bc2ac9f275a.json)|E T|日期与入口|
|[AHR.E11](rule-AHR.md#E11)|[隙间的阳光](../../facts/data/incidents/12475e9d03341f4f.json)|E O|日期与入口|
|[LL.R1](rule-LL.md#R1)|[叛逆的世界](../../facts/data/rules/3688324f10c26273.json)|C A T|槽与附参|
|[LL.R2](rule-LL.md#R2)|[封印的终末](../../facts/data/rules/22eecacc8074c2fe.json)|C P T|槽与附参|
|[LL.R3](rule-LL.md#R3)|[巨大定时炸弹Z](../../facts/data/rules/71774563dbc655cd.json)|C P T|槽与附参|
|[LL.R4](rule-LL.md#R4)|[恶魔的剧本](../../facts/data/rules/49231f667bc39e0b.json)|C E T|槽与附参|
|[LL.R5](rule-LL.md#R5)|[最终计划](../../facts/data/rules/303729c5923728b8.json)|C A T|槽与附参|
|[LL.R6](rule-LL.md#R6)|[SNS恐慌](../../facts/data/rules/fbd89382bc92fad4.json)|C A|槽与附参|
|[LL.R7](rule-LL.md#R7)|[X异因子](../../facts/data/rules/1b09bb639e9c8994.json)|C A P|槽与附参|
|[LL.R8](rule-LL.md#R8)|[我才是名侦探](../../facts/data/rules/a01eec4af41e8652.json)|C O T|槽与附参|
|[LL.R9](rule-LL.md#R9)|[捏造的秘密](../../facts/data/rules/d1135a0bcf0976ca.json)|C A|槽与附参|
|[LL.R10](rule-LL.md#R10)|[真正的怪物](../../facts/data/rules/2b642eddb68b91ce.json)|C O T|槽与附参|
|[LL.R11](rule-LL.md#R11)|[神话收集者](../../facts/data/rules/557be7ad31dea2bb.json)|C O T|槽与附参|
|[LL.R12](rule-LL.md#R12)|[超越世界线](../../facts/data/rules/fec5f0235307fb56.json)|C P T|槽与附参|
|[LL.I1](rule-LL.md#I1)|[不安定因子](../../facts/data/identities/42c8a4c346633100.json)|C A T|制作面与特性|
|[LL.I2](rule-LL.md#I2)|[主谋](../../facts/data/identities/a3bd0de93cbd862f.json)|C A P|制作面与特性|
|[LL.I3](rule-LL.md#I3)|[传谣人](../../facts/data/identities/3cb5a5b765c1c04e.json)|C A E|制作面与特性|
|[LL.I4](rule-LL.md#I4)|[关键人物](../../facts/data/identities/793f5d6a1095422f.json)|C A T|制作面与特性|
|[LL.I5](rule-LL.md#I5)|[因果残片](../../facts/data/identities/0686b8b237d57b47.json)|C P T|制作面与特性|
|[LL.I6](rule-LL.md#I6)|[密钥](../../facts/data/identities/54b474de212701a2.json)|C O P T|制作面与特性|
|[LL.I7](rule-LL.md#I7)|[怪杰](../../facts/data/identities/be338391056d1c33.json)|C A E|制作面与特性|
|[LL.I8](rule-LL.md#I8)|[杀人狂](../../facts/data/identities/1d805adf8da6701d.json)|C A|制作面与特性|
|[LL.I9](rule-LL.md#I9)|[杀手](../../facts/data/identities/1d8571973f95a43f.json)|C A T|制作面与特性|
|[LL.I10](rule-LL.md#I10)|[监视者](../../facts/data/identities/62fe348441f11142.json)|C E|制作面与特性|
|[LL.I11](rule-LL.md#I11)|[网络名流](../../facts/data/identities/d191f3ed7fd74790.json)|C A T|制作面与特性|
|[LL.I12](rule-LL.md#I12)|[魔女](../../facts/data/identities/d5d201a2ef5ed4bd.json)|C A T|制作面与特性|
|[LL.E1](rule-LL.md#E1)|[不安扩散](../../facts/data/incidents/066d291502fe0a89.json)|E A|日期与入口|
|[LL.E2](rule-LL.md#E2)|[代行者](../../facts/data/incidents/82705addb1961cda.json)|E O|日期与入口|
|[LL.E3](rule-LL.md#E3)|[医院事故](../../facts/data/incidents/2eeebf69a95fdf59.json)|E T|日期与入口|
|[LL.E4](rule-LL.md#E4)|[失踪](../../facts/data/incidents/ebfce947ae8ea94b.json)|E P|日期与入口|
|[LL.E5](rule-LL.md#E5)|[希望之光](../../facts/data/incidents/36a3098eea9bb903.json)|E O|日期与入口|
|[LL.E6](rule-LL.md#E6)|[散播](../../facts/data/incidents/9982335bf5a21113.json)|E A|日期与入口|
|[LL.E7](rule-LL.md#E7)|[绝望之暗](../../facts/data/incidents/155fe04a43af8288.json)|E A|日期与入口|
|[LL.E8](rule-LL.md#E8)|[自白](../../facts/data/incidents/acadf1a7e80f6b0e.json)|E O|日期与入口|
|[LL.E9](rule-LL.md#E9)|[谋杀](../../facts/data/incidents/52df9adba39bdfad.json)|E A|日期与入口|
|[LL.E10](rule-LL.md#E10)|[遗言](../../facts/data/incidents/947e43d0580442a4.json)|E T|日期与入口|
|[LL.E11](rule-LL.md#E11)|[骤变](../../facts/data/incidents/6ecf7f38c0991c79.json)|E P|日期与入口|
