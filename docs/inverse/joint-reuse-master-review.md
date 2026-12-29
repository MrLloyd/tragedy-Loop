# 制作槽和主谋许可的独立复核

本轮仅查[任务 3.2、3.4](../../openspec/changes/deduplicate-joint-rule-search/tasks.md)中的制作槽。**网络有条件保持已证，真实历史的全称蕴含仍为未知。** 七条可重放路径未见误删。没有签结、接线或发布。

## 证人和权限

沿用[原定义](solution-space.md)、[冻结表示](joint-reuse-fixed.md)和[核签范围](joint-reuse-signoff.md)。固定同一 Unicode 原串 w，解析为 j，解码为 r，满足 Casting.Valid。从它的初始化出发取一条有限成功整步史 h。要求 [F4](../math/foundation/state.md) 初见、每列完整消息和同一组串都与 q 相等，包括静默尾。只查受理范围内的单席或明示联合三席。初见零步没有线索。任何一次正向重放只提供一个证人。

[输入](../../lean/Protagonist/Input.lean)按席序读列，联合须 authorized，完整检查组宽、非零、各列总数，零或一次回执可唯一补组。格式受理不蕴含可达。用 [Observation](../../lean/Protagonist/Observation.lean) 的 visible、exactView 与 Query.agrees 核对同一末状态。canon 排盘内行而不交换消息。gainsOf 只看第一授权列，联合时是 0。其所需盘差和友好声明均为公开消息。制作、原始标签只在验收侧建立证人，从未作为 q 的补充列。此处不向剧作家、决策器、适配或 UI 授权。

## 从 w 追到固定行

以下对应[关系证明](joint-reuse-relation-proof.md)、[读点](joint-reuse-relation-bindings.md)和[既有复核](joint-reuse-relation-check.md)。逐根类型和公理见[运行记录](../../lean/audit/joint/reuse/slot-review/verification.txt)。

|实际调用|成立的条件及限制|
|---|---|
|[SlotRelation](../../lean/Protagonist/SlotRelation.lean) 的 fromRaw、formal_iff|同一 w 依次 Json.parse、Casting.parse、Formal.read 的 F2.获配空诊断、Formal.load r allow。parse 反演为 decode 和 Valid。孤立 load 不反推 Valid。|
|[SlotValid](../../lean/Protagonist/SlotValid.lean) 的 checks、reads、distinct|在 schema、点 0、制作视图和单位实参下反演 F2.Valid 的首错短路。前十项通过后获配在 castDef :: deps，角色在 deps，不能拿全库任意重算代替。由 F1.A 的长度与去重长度相等取无重名。|
|[SlotFields](../../lean/Protagonist/SlotFields.lean) 和 [SlotReads](../../lean/Protagonist/SlotReads.lean)|只对 covered 4 所核的槽及自带身份根沿余库传递读取相等。实际参数 m、y、有序 x、extra.b、extra.added 来自同一兼容行，缺省按原选项解码。由可读性、检查和类型取读数成功，与 Make.loadSlots 逐项对照，局外人候选扣自带及 BTX+ 因果残片。这个五字段结论不能套给整份制作。|
|[SlotValues](../../lean/Protagonist/SlotValues.lean)|排除临时工？，沿名单同步折叠，解出原序 ps，姓名列等于 F1.A 过滤普通卡。补足 SlotReads.load 的 remaining，任意 allow 皆可加载。局外人与模仿犯另处理。临时工本人和衍生卡不同。|
|[SlotRows](../../lean/Protagonist/SlotRows.lean) 和 [SlotBridge](../../lean/Protagonist/SlotBridge.lean)|全允加载给 Evidence。用同一获配表达的行列和袋比较得排列，只有空来源无背面的平民被 filled 去掉。显式来源按正式袋，省写按 source 解析，多种来源的歧义另过缺来源守卫。背面和来源重数随槽保留。比较在 Make.slot 解码后继续成立。|
|[SlotSupport](../../lean/Protagonist/SlotSupport.lean) 的 raw、paired、criterion、original|受限加载与全允证据按同一 Formal.values、F2.槽 的单值性对齐。按允许域长度排序，姓名无重复才可 lookup 后同时置换姓名和槽。净袋等于必填库存，差额补标准平民。exactTest 当且仅当原序逐对允许。背面传给 allow，具体 restrictSlots 忽略背面。|

Input.roles_eq 只展开 [Make.roles](../../lean/Protagonist/Casting.lean) 的既定实参。Formal.load 构造的 board 地区为空串、延迟选项为单位族，不能充当实际计划。exact_iff 和 [assignment_iff](../../lean/Protagonist/Matching.lean) 给每个 shrink 各自的有界地址存在，不能把一个开关的下标用于另一个。necessary 给 possible，反向不成立。例见下方单边否决。

块须先定位 paths[i]，外部 e 属于该块的 product，原串相同且 effective 确为该次 checked 结果。prepare 检查外部非空和坐标无重，标签按层和位置区分。restored 用 advance 后 finish 补完表，不能把未扫区域当拒绝。formal_pause 还要求 Bridge 和 fixed，才对任意 n、x、y 保留整行于 pump 后 resume 的域。scan_safe 另要求旧域已含整行。全允 allSlots 和空线索 noGains 已消去加载前提，未制造调度地址。checked 失败落 unknown，checked_safe 的 test 恒真。U 强制 unknown，不能拿 fixed 的前提去解释 U。

[Main](../../lean/Protagonist/Main.lean) 经 [Protocol](../../lean/Protagonist/Protocol.lean) 的 serve、request 到 [Session.start](../../lean/Protagonist/Schedule.lean)。makePlan 对 rankedSeed 做 prepare，优先排列特殊组合，许可仍取原 q。Plan.family 经 assemble、branch、roles 到匹配。Session.page 的 universal 直接按原串地址 examine false。这里没有调用 SlotSupport 或新增验收代码。原串旁路不证明结构页没有误删。

## 网络层的两个不同问题

记 P 为首盘姓名追加神灵、转校生后去重，G 为 [gainsOf](../../lean/Protagonist/Propagation.lean) 的有序列表，重复行按 zipIdx 分开。D、R 取 networkFormula P G。初域含每个主谋姓名和各来源的同区、流言两值。

1. [atom_iff 和 exact_support](../../lean/audit/joint/reuse/slot-review/Review.lean) 证明原子 a 留在 inference 当且仅当存在 V 包含 a、V ⊆ D 且每张表都 Models V。正向取稳定终域，借 propagate_iff 反向包含得初域界。逆向把同一 V 的逐表支持交给 propagate_iff 的保持方向。network_eq 将扫描建表与公式对齐。再代入 master_iff，只有非空 G、y 为 FS.R3、x 恰为单项 FS.R6 时才须对原序每个正面主谋给此证据。
2. [inferred](../../lean/audit/joint/reuse/slot-review/Witness.lean) 给更易检查的充分条件。取同一函数 u，主谋取 m ∈ P。每个 i 若 m 在 here 中可取同区，否则只能取流言。同轮任意 i < j 禁止双流言。按 u 过滤初域得到 V，来源表选 (m,uᵢ)，配额表选三行之一，每行同时支持两端。pairSupports、keeps 把这组行送入真实传播。这里无需先假定队列稳定。
3. 对固定 m，存在上述单值赋值等价于每个轮号中 here 不含 m 的下标至多一个。必要性由强迫流言得出，充分性把所有其余位置设为同区。变量名有固定前缀和不同自然数后缀，与主谋键不相交。该等价仅解释完整赋值。两次同轮 here 均为 {乙}，P={甲,乙} 时，甲仍可逐表借不同支持存活，固定甲却必双流言。故不能由终域反推单值赋值，更不能反推真史。

## 从真史寻找赋值

规则前提取 [FS.R3](../../facts/data/rules/4ccfefbd4e7a33e6.json)、[FS.R6](../../facts/data/rules/8ff617a0561ece90.json)、[FS 主谋](../../facts/data/identities/c6319a0ee0d7bd24.json)与[逐键核对](rule-FS.md)。组合给关键人物、杀手、主谋和传谣人。主谋可在⑤给同区角色或所在版图一密，流言每轮一次给任一版图一密。以下是对正式表达的人工反查，列出把实际 h 送入 inferred 仍需的归纳条件。

- **首盘覆盖。** Query.rows 只看首条手牌前首个带阶段轮初的盘面。[Flow](../../lean/Rules/Flow.lean) 在复原前已处理手下初区，复原点 6 先装 [restoreLoc](../../lean/Rules/DealRestore.lean) 并清死，后发手牌。正常首盘旧 loc 空，角色差分应覆盖所有即时登场卡。转校生按日、神灵按轮可缺席，P 补入两者。首盘白名单为大小姐、医生、护士、职员、男学生、女学生、神灵。大人物、UP主、模仿犯、局外人、临时工等即时出现就关闭推断。不能仅由名单 all 为真推出名单完整，空表也会通过。
- **发布归纳。** [executePatch 和 execute](../../lean/Calculus/Machine.lean) 以旧快照做预写，再从中间快照求整批更新，最后调用 [History.publish](../../lean/Rules/History.lean)。盘面用冻结和当前各自的 settledLoc 或 loc、dead、正数 tokens 比较唯一键。通常盘差在原消息前，含 C推理、事件、终局时在后，同时标志不再写盘。复原手牌不属例外。consume 仅在旧 phase 为字符串 5 时先用旧 cycle、live 取 here，再折入整条盘差。角色死、撤下均删除，复活和换区覆盖旧行。必须保持读前 live 与最近公示的活卡位置一致，不能用结算后的移动或死亡倒填。轮号初值 1，轮变更新 cycle，旧 gains 保留。局内相同公开行无差分，不能据沉默推断没花次数。
- **数值行。** consume 读版图实物密的可解析自然数赋值，不比较旧值。撤下、角色密、希望绝望折算不计，正数下降仍会被读。[Stock.balances](../../lean/Rules/Stock.lean) 对版图密扣后加、封顶 3。要把读数解释为增密，必须排除非增长的数字改写和重复发报。④回收进入⑤只写阶段及回收字段。[五强制](../../lean/Rules/Forced.lean) 处理御神木卡间转移、移动、不安增减，不能把卡间密当版图密。点 33 可先公布实移，34 清 settledLoc，35 清请求后才到任意。跟随资格冻结不等于延用移动前的 here。
- **发动与结算。** [五任意](../../lean/Rules/Passage.lean) 结束切到六，友好经[公开声明](../../lean/Rules/FriendlyDeclaration.lean)才进拒绝判定。任一友好声明连同遭拒都会使整列 gainsOf 为空。[powersTable](../../lean/Rules/Acts.lean) 的操作者取 live，死者不能用主谋。[origins](../../lean/Rules/DuskRequests.lean) 的额外原点只有大人物、UP主。[当前身份](../../lean/Rules/DealLayout.lean) 的异模组修正及 [skill](../../lean/Rules/Power.lean) 的怪杰、深潜者、无面者代用不能仅靠同名推入这组 FS 槽。普通主谋只能选所在版图，远方没有该目标。传谣人加的是不安，杀手的九阶段不属于五。按这组来源，单次选取的版图增密载荷只有一个目标，无同载荷移动和死亡。点 108 提交，111 登记 pendingAct，返回任意菜单前已记账。disposable 查同一 FS.R6 和密的轮内 spent，跨日不清。下轮 [Round.reset](../../lean/Rules/Round.lean) 在复原点 6 重置 actRow。满密仍可能记账，只会少见一次增长。
- **未闭合处。** 若上述盘面同步、名单覆盖及每个被读下标到同轮不同提交的对应在所有可达前缀上成立，把非同区项映到相应 R6 登记即可应用 inferred。同区即使实际花的是 R6，也可在放宽网络取同区。本轮没有对所有原始成功边证明这一对应，特别是中断、死亡触发、特殊发布和跨轮清理交界的同步不变量，也没有形式化证明所有合法写法下首盘白名单足以排尽额外来源。因此不能把条件推导升级为无条件同史定理。

## 可复算的边界

[脚本](../../lean/audit/joint/reuse/slot-review/verify.py) 检查八个模块的 218 个显式声明根（133 条定理、81 个定义、3 个结构、1 个归纳类型），不统计编译器生成的辅助项。八份旧检查覆盖九配置、BTX 双贡献省写和重数、MC 歧义和错源、AHR 成对面、BTX+ 覆盖、拒绝与暂停。新增测试直接从[夹具](../../lean/audit/joint/fixtures/)取制作和标签，在同一重编码原串上 beginGame、takeStep，重新 groupedView，不使用保存的 views。每个末点分别验证席 0、1、2 和联合。共 591 步、28 个末点视图，均通过。没有穷举分支或每个中间停点。

|路径|步数|实际主谋|学校线索的轮号和同区活卡|
|---|---:|---|---|
|same|92|大小姐|1 大小姐，1 空|
|spent|90|大小姐|1 大小姐|
|cross|161|职员|1 大小姐，2 空|
|miss|82|大小姐|1 大小姐，1 大小姐|
|alternate|92|大人物|白名单关闭，无提取|
|cross 改神灵|37|神灵|1 大小姐，第二轮才登场|
|cross 改转校生|37|转校生|1 大小姐，第二日才登场|

延迟例替换第 4 卡与初区，分别设 loop 或 day 为 2，取原标签前 37 步。首盘没有真实主谋，追加名单仍能支持。未发现可重放的同史误删，故无最短误删路径。

合成反例另计。两个同轮空区线索把域删空，换轮各可用一次流言。单条空区只迫使一次流言。阶段、死亡、密同报的构造读旧活卡。匹配图 [[],[0]] 配库存 [0,1]，关收缩有两个空地址，开收缩零地址，两者均无解。仅拒绝 same 制作的大小姐主谋边，图仍 possible，固定原配失败，checked 未知，U 仍通过。后者是人为许可函数，没有对应授权历史。任何这样的局部失败都不能据以宣告原问题无解。
