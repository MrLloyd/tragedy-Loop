# 第 3 组 · 剧作家身份查询与本人回执

**可以离线复用 J 的制作身份、当前身份、有效无视友好、生存位和本人局部回执序列。完整角色面板和行动投递仍不能签核。** 两个相邻整步反例分别改变取消禁行、从者保护。LL 的两个合法齐参前缀还表明，本人收到同一份回执时，可能在全组中占不同槽。

[主检查](../../decision/audit/author_view/check.py) · [逐路径统计](../../decision/audit/author_view/results.txt) · [定向检查](../../decision/audit/author_view/boundary.py) · [定向记录](../../decision/audit/author_view/boundary.txt) · [前次复核](visibility-review.md) · [当前防护](visibility-guard.md)

## 命题和数据边界

按[架构 02、05、09](../architecture/README.md)与[任务 3.1、3.2](../../openspec/changes/support-seat-decisions/tasks.md)，只在决策器验收端比较值。ADR-002、006、007 的正向数学层给出合法整步和观察，正式执行层产生前缀。ADR-005、008、009 的可信适配持有句柄。[ADR-018](../architecture/decisions/018-seat-decision-visibility.md)限制策略输入，[ADR-019](../architecture/decisions/019-choice-order.md)限定选择组。ADR-017 求解器的数学逆像、实现和授权入口均不参与本检查。没有改规则、引擎、展示或投递，也没有启用优化。

- 规则依据为[基础规则的无视、希望与绝望](../../facts/text/articles/156717aa7f6b1574.txt)、[双临时工 Q400](../../facts/data/faq/bd92ec86ba1479f6.json)。先后关系采用项目裁定。主人公策略只读公开信息是[产品约束](../../openspec/changes/support-seat-decisions/specs/seat-decisions/spec.md)。验收中对照的主人公本人列不得转作策略输入。
- 固定同版规则和四席九配置。h 为正式初始化至任意成功整步后的有限前缀，含空前缀、静默、复原和终局。V_s 为本席初见、公开列、本席公私交错列及删零的一维选择组。J 另有[现行投影](../../decision/visibility/__init__.py)保留的仅 J 提交参数与此前本人消息数。未把真实组、待验字段、步号、等待、通知和菜单放入同观键。下文身份恢复只用 J 初见和交错列。
- 对字段 Q，存在恢复函数当且仅当同 V 的任两条合法历史有相同 Q。正向由代入成立，反向对每个可达 V 选任一原像取值，恒定性使定义与选择无关。下面给出构造和反例。结论不涉及任意伪造 JSON 或未完整发布的半步。

## 从定义逐前缀恢复

以下是对现有表达的数学推导，前提为同版正常初始化、完整有序发布、[位置与库存不变量](../../lean/Rules/Invariant.lean)、正式解码与规则求值一致。没有为本次检查新增 Lean 全称定理。独立验算只在可信端从消息重算，未用状态填补缺项。

1. **制作。** [初见](../../lean/Rules/Protocol.lean)对 J 保留配置，补齐可选项。[F1、F2](../math/foundation/config.md)和[制作表达](../../lean/Rules/CastingExpr.lean)先让模仿犯复制原分配，再执行 BTX+ 的单点覆盖，空面按表达取平民，有序表里两面均保留。故 f₀ 唯一。[初始安装与复原](../../lean/Rules/DealRestore.lean)对临时工另建问号实体，初始同面，复原时本体改平民。问号实体没有独立 made。制作值始终按初始名单保存，不能在回看时拿当时 roleMap 当制作表。
2. **当前身份。** [开局](../../lean/Rules/Flow.lean)安装初槽和初始身份，所在、死者、筹码、附着均空，槽为空或零。[current](../../lean/Rules/DealLayout.lean)初值遂为上述每张实体正面。对任意后继，[机器](../../lean/Calculus/Machine.lean)先预写再提交，用保留步前冻结行的步后快照运行 [publish](../../lean/Rules/History.lean)。secret 遍历固定实体域，将 current 与 freeze current 对比。展开该表达，动态读取为身份表、模组规则字段、附着、槽、所在、死者和实物，均为直接字段或其表达缩写，冻结替换覆盖这些读取。没有需要穿透动态库调用才能冻结的身份查表。值不变则无项，改变则恰一对实体名、新身份，只发 J。顺序覆盖这些对，归纳得到每一步的 current，包括表里、MZ 附着、BTX 不安、AHR 实物、HSA 死者、跨轮及决战重置。步内暂变又复原不构成查询点。
3. **实物与有效无视。** [F4](../math/foundation/state.md) 的盘面差分按键更新，撤下删键，空盘起算。实物键为位置和种类，正式库存唯一且正，角色与版图名称不相交，缺格计零。差分逐格覆盖恰恢复该映射。盘面使用固定词表、十进制数和分隔符，任意事件标题不当作盘差解析。依[同模组身份表](../../lean/Rules/Constants.lean)、[计数](../../lean/Rules/Stock.lean)和[有效位](../../lean/Rules/FriendlyLayout.lean)，希望正数时为假，否则下列任一成立即为真。
   - 当前身份有普通、必定或傀儡无视特性。
   - 绝望正数，或纸老虎的不安加绝望至少二。
   - 当前为密钥且选 LL.R9。

   AHR.R6 调整后两位，不改变第一位。[Round.ignores](../../lean/Rules/Power.lean)只取第一位。该布尔值不表示必拒、可发动或能选某目标。制作值也不能代替当前身份。
4. **所在、生死与 live。** 每个角色盘格同时给出地点和死活，撤下恢复候场。死亡集包含于有位置者。按 [StateView.board](../../lean/Rules/StateView.lean) 与 History.panel，存在 settledLoc 时二者均展示它。此时 status 的 live 仍读底层 loc。[实移](../../lean/Rules/DealMove.lean)逐原位置键构造直接移动，保留所有键，目标获准时只到四版图或远方，否则留原处。④方向、⑤强制、⑦事件的暂存分别见[放置](../../lean/Rules/Placement.lean)、[五强制](../../lean/Rules/Forced.lean)、[七段](../../lean/Rules/EventChoice.lean)，在[相应提交](../../lean/Rules/Event.lean)清除。对仅移动在场者且移除者不重新进入的这些批，暂存不改变在四版图或远方的成员集，死者位直接取同一行。因此展示位置属于这五处且未死等价于 live。核对移动源时，④[方向指令](../../lean/Rules/DealActions.lean)遍历 live，⑤逃跑来自生者，⑦[事件移动](../../lean/Rules/EventEffects.lean)的失踪显式检查 live，可疑信件取生者邻域，孤守取排除当事人的生者邻域。未获指令的移除卡按原位处理，未进入新位置。另见[位置键证明](../../lean/Rules/PositionMove.lean)。未独立形式化穷尽所有实参。即使 live 相同也不能倒推冻结原位。

以上恢复函数对任意满足前提的 h 逐项等于查询，因而同 V 必同值。反过来查询相同不要求历史相同，不能据此合并策略缓存。前缀回看只折叠保留列，跨轮不截掉旧消息。初见和当前盘均不能代替完整记录。

### 实际查询边界与反例

[Turn](../../preview/adapter.py) 取 board.roles 的键，经 [Engine.project](../../preview/native.py) 把 now 和名单交给 [status](../../preview/status.lean)。后者按 schema 逐字段解码并比对 render，在空冻结、历史及环境的只读快照求 role、ignore、live。上述三式只依赖当前行与静态规则。areas 是固定版图。整组推理还返回 deduction，含 C 席及商议、日期和字母表，供正式控制使用，不能整体交给 J。made、loc、dead、tokens 和 flags 由 Turn 另组装，只有 J 视角有 characters。调用者应一直传开局 made。

[友好提交](../../lean/Rules/FriendlyEffects.lean)会写 free 与 protection，这两个集合没有对应的通用盘差键。定向检查对比下列相邻真实句柄，两个端点的 J 初见、公开列、交错列、行动、组及三项身份查询均相等。分别有一个角色的对应成员位翻转。数字仅供可信复算，表示完成的边数。

|输入|切点|无法恢复的位|
|---|---|---|
|[壬](../../decision/audit/special/壬.jsonl)|50 → 51|free，取消禁行|
|[双移](../../lean/audit/joint/choice-outside-move.jsonl)首对输入|170 → 171|protection，从者保护|

一条边和一个成员位足以否定整步域的完整面板唯一性。两者都是自动边，实际适配会 expand 到停点，未证明两个端点都可供请求，也未证明仅在稳定停点就能恢复。locked 由[换日](../../lean/Rules/Passage.lean)读取到期表，未发现同观分歧，亦未证该表由可见列确定。三项均不纳入安全子域。最小后续工作是先界定可见停点，再对每项单独证明，确需新增回执时另审授权、发布时间和跨模块影响。

## 混合回执的双向范围

固定一条成功边的实际分量行 R。令 L_s 为依原行次序保留受众含 s 的参数向量，删除空受众和其他席，不去重。局部槽用非空批次序号和批内本人序号表示。[Joint](../../lean/Rules/DeathChoices.lean) 的 sure 无人且空参，choice 只有一席，product 逐因子追加，兼容过滤只删整行。selected 按整标签取首个匹配行。receipts 对该行逐项产生一条本人“选择”，保留完整字符串数组。故按行长度归纳，投影正好是 L_s。首行 audience 用于控制，不能用来替代实收分量。

反向过滤本人列中的“选择”，按一维非零组依次切取 n 项。每一步下一块长度已知，前缀消去后归纳唯一，末尾必须耗尽。重展平与重数回写恢复原选择子列及组串。该逆只对**本人局部参数和组关系**成立。无回执的自动项不留洞，重复参数仍占不同槽。未给分组且有两项时，最少需要区分同组和两组。公开“同时”标记、跟随消息、参数消息不能代替它。J 的组从可信逐边计数得到，正式 observeGrouped 不接受 J。

|节点族|回执与可逆范围|本轮实测|
|---|---|---|
|[五强制 33](../../lean/Rules/Forced.lean)|J 依次收鬼魂或心理医生目标、御神木目标与种类、胆小鬼起点与去向等实际向量。空因子无槽。预写 jointChoice 再发回执|双分量一批|
|[七段 310](../../lean/Rules/EventChoice.lean)及续段|预写 eventSelected。普通选人、版图、种类、移动、调用名、声明身份等按[逐事件表达](../../lean/Rules/EventEffects.lean)保留向量，不把目标名当来源。教主两遍分批，双临时工按实际非空项同批|一、二分量，顺序、反序、齐参及⑤ AI 调用|
|七段 LL.E2|首段 J 指派，次段各 agent 各收本人目标。相同代行人可收多槽，不同席删掉彼此坐标|两席齐参、换槽、替换单个私参|
|七段 HSA.E4 孤守|普通路由按人列给目的地。同地合并分支先按 unionMembers 首现次序收一个路径，再按各轨 other 投回，空轨不报。已知各轨名单时可按同卡一致性去重还原。仅回执不能假定知道名单、交叠或全局坐标|一条路径一个非空分量，未实测多轨重叠|
|[九强制 501](../../lean/Rules/DuskFlow.lean)|地缚按原附着次序收 J 的宿主，原宿主及无目标项不报|两次单分量|
|[九参数 508](../../lean/Rules/DuskRequests.lean)|J 的丧尸目标、UP 主附着、强制死亡目标、杀人狂多原点等依次收取。到期、临时工等确定项不报|单分量，另测自动在前而 J 仅一槽|
|[各死时触发](../../lean/Rules/DeathTrigger.lean)|按死亡布道者收 J 的信众目标，空域用 sure。此处直接在原盘重取 sermon，后续移动或放弃另步回执|七死时一项，未逐个触发入口造局|
|[邪教 25](../../lean/Rules/Placement.lean)|[禁密标签](../../lean/Rules/DealMove.lean)整列一次回执，内部按卡、区域或放弃、位置列、分隔符编码，不按分隔符数增加组|25 次|

对普通 Joint 标签，给定节点名与本人分量可按席名、参数、分隔符重写本人子串。现行参数来自封闭名称域，不含独立分隔符。不能从子串还原节点名、隐藏负载、原始因子号或别人的参数。仅 J 提交时现有 actions 另存完整本人参数，孤守也保留原路径。多人控制不复制整标签。

**为何未制造 J 与主人公同边混控。** [入口](../../lean/Rules/EventOccurrence.lean)中 AI 调用只有一轨，实际多轨只来自两名临时工，同一事件同一段起步。教主是单轨串联。按[归属](../../lean/Rules/EventLayout.lean)，⑤ AHR 调用归 J，其余按调用、事件键取队长或 J，自白替名固定 J。双轨可能分叉的嵌套只由 MZ.E11、AHR.E7 引入，子项均沿同一外层 owner 或自动。LL.E2 首段只指派主人公，第二段同进度按各轨所存席选人，空目标不产生选择。故在正常轨初始化、推进和指派保存成立时，非空分量要么只有 J，要么只有主人公。其余 Joint 族全部由 J 选择。未把默认缺失 agent 的 J 回退当作合法混控证据。此为代码结构推导，未独立机器证明全部可达轨不变量。

**最小分歧。** [事件输入](../../lean/audit/joint/choice-events.jsonl)第 1、15 行起，MZ 同席两次与齐参的展平列相同，组尾分别为两个 1 与一个 2。第 85、99 行起，LL 的两名代行人在顺序、反序和同时三条路径末各自同观。再交换齐参指派和相应目标槽，主人公各自仍同观，J 的记录变化。本人第一槽可对应全组第一或第二槽。一个跨席顺序关系或一个全局槽区别已足以破坏唯一性，不应补授。另在 139 后只换一个合法目标，提交后仅对应主人公观察改变，J 没有新增行动。若下一组需要绑定，先在同观类上证明局部槽语义及共同可提交参数，无法证明就关闭该族。不得靠实际菜单、隐藏标签或原步号补齐。

## 复算与限制

根目录执行以下两条命令，需 Python 3.12、断言和现有 Windows 程序。证据只输出统计与定位。

~~~powershell
python -B -X utf8 decision/audit/author_view/check.py
python -B -X utf8 decision/audit/author_view/boundary.py
~~~

主检查对 46 条路径（32 条核终局、14 条定向）逐边 step，按实收累计，逐席与实时 observe 及终点截回对照，主人公用单席分组，J 比较实际投影。按全值归类，控制仅作比较对象。齐参对照提交参数、实收及可取得的冻结行。共 4,808 切点、19,232 席次、5,525 个带席观察类，29,335 角色次含 8,614 个有效无视真值，13 对身份变化，15 处展示位置不同于原位。未发现角色查询首差。覆盖跨轮、换暗牌、代行、[特殊终局](special.md)与真实控制不恒定。定向检查另跑 61 切点混排路径和原句柄回看，不并入主表。两份脚本均未执行策略。没有对全域投递、候选、评分、缓存时延或模拟非干扰作验收。

[正式记录](../../lean/audit/algebra/official-931c8fd1c8.json)与[清单](../../lean/audit/algebra/release.json)核 forward 为 931c8fd1c8f11c7343ee024d41d5c6e35feb13c9b4d17411b91776fe335bf5fe。status 为 cd1001dfcf822dfe876325c07f08fc269bc36200f7c28eea8c38a167313ad6c9，源码原始字节为 5edd4abec171b53669dd212d56edddf3b60636a02ce8173593f114de0a42ef79。[构建脚本](../../preview/build_status.py)复用库对象，现行 native 只锁 forward，本次另锁 status 和源码，并负测缺 roleMap 拒绝。摘要匹配与字段往返不证明该副本由此源码及同一组对象构建。未重建或独立认证二进制来源。工作树按指定 3c33cce 使用，Git 所有权检查阻止独立确认，未改配置。
