# 单步表分桶的独立复核

基线 5ce327c。先从原定义和调用链推导下列不变量，再核对[分桶稿](joint-reuse-buckets.md)。**在仅替换 Key 的桶定位函数、保持完整结构判等和下述前提时，未找到实质反例。** 此结论供[任务第 1、2 组](../../openspec/changes/deduplicate-joint-rule-search/tasks.md)复审，不能替代主调度核签、程序验证或启用决定。

## 1.1–1.2　对象与不变前提

按[架构](../architecture/README.md)第 02、05、09 节及 ADR-002、005、006、007、008、009、017、018、019，正向层独占合法性、结算与发布，联合求解器反查，UI、适配、决策器均不参与。按[来源约定](../../facts/canonical/source-policy.md)只读核对。[Q400](../../facts/data/faq/bd92ec86ba1479f6.json)讲事件同时结算，授权选择分组依据 ADR-019 与 [F4](../math/foundation/state.md)，不能从该问答推出额外可见权。

固定 FS、BTX、BTX+、MZ、MC、HSA、WM、AHR、LL 中任一正式四席配置。取单席 0、1、2 之一或明示授权的有序三席。含初见零步及正常首盘复原完整发布后至首次决战入口或直接终局的适用查询。按[原定义](solution-space.md)，E 是全部有限 Unicode 原串 w 与有限完整标签串 h 的对，要求解析、解码、制作和初始化成立，逐整步成功，初见、每列消息及非零选择组序列同时等于 H。允许重复、秘密、自动、中断和静默尾。各列取自同一次重放。不能拿主持制作、别席私信或未来记录补输入。

沿用[已核签范围](joint-reuse-signoff.md)和[固定表示](joint-reuse-fixed.md)。[九配置依赖](joint-reuse-dependencies.md)及[读点绑定](joint-reuse-relation-bindings.md)对本差量没有新增读者。例如果 FS 同一反馈有不同来源且限次不同，未知来源取并，不能据桶删去其一。每层以同一真史填各激活行，旁路补齐，未证条件取上界。初域含真赋值时，每次冻结域修订仍有该行支持，故严格删值不删真史。M 张固定表、N 个原子，初排和每次严格删除最多各唤醒 M 张，至多 M(N+1) 次出队，末次相关变化后复查全部读者才稳定。桶不加入队列，不细分余类，不改变最早检查点，改深从原域重建。这里沿用已有来源及传播前提，未重新翻译全库，也不声称现行程序已实现全部关系。

## 1.3　从调用反推最小证明义务

[StepReuse](../../lean/Protagonist/StepReuse.lean) 的 original 只分两支。norm(w,s) 返回 normalize 的整个 Result (Option Normal)，exec(w,s,n,l) 返回 execute 的整个 Result State。二者固定同版 [Round.program](../../lean/Rules/Round.lean)，包括装配后入口与终点修订。w 即使未传入正向函数也保留。按[机器定义](../../lean/Calculus/Machine.lean)逐字段核对如下。

- s 保留 now、pc、顺序日志。每个 Event 保留 label、messages（受众、种类、参数）、after、next。snapshot 会读历次 after，record 在原日志后追加，无法从深度或最后一步还原。
- n 保留 mode、discussion、dom、binding、node、env、tail。执行绑定 values，求 pre、消息、patch、出口及发布，最后记入完整 l。节点编号不能替代节点、环境和续栈。execute 自身不替调用者检查 accepts，合法性依赖 normalize 之后的真实标签枚举。
- l 保留 auto、draw 或 pick 的有序席组和全部有类型 values。Normal.labels 对 dom.enumerate 每行配上 n.mode。快速路按 nextRows 的既有选择及 uniq 取列。来源若在参数中须逐值比较，调用来源另存地址，不把调用地址加进纯步键。

### 表的解释及逆构造

固定 Owner o。给合法有限表 T 的解释为每个 k 的 T.get? k，值域为 Option (Cell o k)。要求实际 BEq 当且仅当完整 Key 相等，等键等散列，空表全缺，插入及扩容满足 Std.DHashMap.get?_insert，枚举满足 mem_toList_iff_get?_eq_some。无需散列单射。若 e : i = k，插入 i 的值 u 在 k 处为 some (e ▸ u)，异键处保持原查找。对 e 作等式消去即同型，任意两个 Cell 的 value 都等于 original k，valid 的证明无关，故两格相等。此论证不允许用桶相等构造 e，也不允许把错误、空终点和缺项合一。

从空表按插入史归纳，上式独立于桶号。在另一定位下将有限定义域的每个依赖对插回空表，定义域内最后一次同键写入给唯一格，域外从未写入，仍缺。交换两种定位重复即得逐键恒等。逆构造需要完整依赖对，不能由摘要反解。固定一次运行只用一种实例，禁止就地换散列解释旧桶。

merge 是左折。对任意列表 xs 归纳，结果在 k 处为 some v 当且仅当底表原有该值或 ⟨k,v⟩ 属于 xs。归纳步先把首项插到底表，再用同异键两式，重叠处由唯一性消去覆盖顺序。因而 delta.toList 即使重排，甚至抽象插入列重复，命中集合与值均相同，缺项也相同。这解释了 uniqueCell、merge_some、committedScope 和 resumedScope 的条件。若格另存首次来源等可变信息，这一步需要重证。

### 试算与十种来源

同一计划两边 base 与 delta 各自逐键相同，newest 的依赖票列逐位相同。先 delta 后 base。命中不写表，未中产生 original 的完整格并写 delta。两支均前插同地址、键、答值和 miss 的票，故后继仍相关。反向从同一初态按票的时间序重放，查找决定唯一分支，不能凭结果值猜是否命中。afterScope 保证异键不干扰，Chain.next 经 resume 保持查找，onceScope 给成功链每键未中次数至多一，初有则零。首次缺项且确有请求才取一。discard 只回 base。此为逻辑请求计数，不能据此断言编译后物理执行次数。

下表每格只准复用同一有效表内完整相等的 norm 或 exec，两个方向同理。P 提示、F 结构、U 原串、A 旧项。

|配对|碰到相同步后仍独立的工作|
|---|---|
|P/P|各 turn 的首中位置与短路计数|
|F/F|各层族下标、空洞及预算|
|U/U|编码高位别名的各原始页、深度与重复行|
|A/A|相同旧态的两个队位各消耗一次|
|P/F|首中未访兄弟及结构静默后继|
|P/U|快速去重列不能覆盖原标签列|
|P/A|新计划内各自查目标，旧报告失效|
|F/U|压缩写法不覆盖前置空白写法，快慢域分开|
|F/A|结构下行 k 步的余深 b(c)−k 与旧项 b(0) 分开，即使相等也不由本表共享森林|
|U/A|旧前缀只接自己的后缀，不消费 U 地址|

实际 A 先于新页，反向配对是请求引理的检验，不改变排程。b(c)=c+4×最长列长+16。零层用 initial，正层仅按已有 noHermit 守卫及 Plan.Shared 等式取族，turn=4 的 c=1 不减预算。

## 1.4　逐出现位置提升至原域

[遍历](../../lean/Protagonist/StepTraversal.lean)中 ask 由上节保持，done 无请求，bind 按第一次相同答值进入同一续行，map 只改值。外层归纳余深，每个正深节点内归纳剩余有限标签列，子树降深，新列可更长。规范化与执行为下游纯调用，不等候本表父项。

1. [提示](../../lean/Protagonist/Search.lean)先判全等，再判启用的前缀剪枝，再看零深。正深规范化错误置 failed，ok none 无子。first 从左访问，命中原样返，不访问其右。未中把本项四计数与尾逐项加，失败取或，因此先错后中仍失败。执行错误不加成功步，成功经 explored 加一步，53/54 加 sequences，310 加 effects，20 加 pairs。
2. [森林](../../lean/Protagonist/History.lean)零深仍 inspect，不合前缀计一次 cuts。相容正深先下探，全等再把本态放首位。allRows 先算右尾，返回左 states 接右，steps、cuts 相加，failed 取或，不因失败跳过另一支。follow 成功加一步，失败只置标志。缓存命中照计逻辑步。首中规则不得移到森林。
3. 固定计划根以来源及 turn 或 consumed 区分。first 用 (i,i,i)，allRows 用 (i,rest.length,i) 记录原下标、访问序、返回槽。再由 site 区分规范化、执行及子递归。沿父路径逐帧附加，反向剥去末帧唯一回父槽，兄弟下标不同。故同标签两位置可同值但不同票。仅对实际访问的位置成立，空页、短路尾与未请求的停点没有虚构票。newest 是逆序，恢复访问须反读。地址唯一限单次计划执行，回滚重试可以重复地址。
4. [调度](../../lean/Protagonist/Schedule.lean)中 visit 先 Init.fetch，解析失败或无根给空，初始化错误上传，有根才 rooted。priorItem 直接接旧态。finishHint、checked 先看失败，再取命中。由 hint_eq、full_eq、visit_eq、priorItem_eq、workItem_eq 及上述更强的票归纳，每项答案、表解释和后续位置相同。one 只在成功时 accept，逆序前添 saved。归纳剩余 work 得同一响应与有序历史。run_strip 仅说明擦表后的结果，不能单独证明轨迹或未中数相等。

正向解码每个 Hit 为原串和完整日志标签。P、F、U 自合法同串根沿成功边到全等点，A 由 [transfer](../../lean/Protagonist/Equivalence.lean) 保持 Anchored 后接同串旧日志，末点重验。record 只追加，按 [forest_labels](../../lean/Protagonist/HistoryProof.lean) 可取回后缀。反向固定 (w,h)∈E，取 d=|h|。[writing_surj](../../lean/Protagonist/Writing.lean) 用 UInt32.size 进制逐 Char 编码，长度 m 单列保留尾零，空串、非 BMP、任意有限长度均在枚举域，解析是否合法另判。令编码 i，J(x,y)=tri(x+y)+y。fair 两次给外格 (J(m,d),i)、内格 (m,d)，故 turn=3J(J(m,d),i)+2 的 U 恰取 w、d。每一步在完整域有对应行，[授权投影](../../lean/Protagonist/Observation.lean)只追加，故所有前缀 fits，较早全等不截断，零深全等收末点。重复行可任选一条构造见证，保留全部位置。

因此[断面定理](../../lean/Protagonist/Fairness.lean) pending_iff 的 saved 与 i≥turn/3 的未决 U 真完成集之并恰为 E（此处 i 为对角序号）。页内可把当前格拆为已验、正在返回及未扫槽，按上述递归逐槽替换保持并集，短路提示不承担 U 覆盖。输出才取剧本类 S 与适用游戏键 Q，additions 按首次新键发布，不能从键还原唯一历史。r 个旧项逐项出队不增 turn，此后每个整页含空页增一。固定可运行计划从零开始持续成功正额度，第 r+turn+1 项处理该格。有限桶扫描、有限标签树和有限 work 保证单批数学终止，不保证无限域结束、无限失败或反复换版时进展。

## 1.5　按输入行归纳

[Main](../../lean/Protagonist/Main.lean) → [serve、request、handle](../../lean/Protagonist/Protocol.lean) → Session.run。初始无记忆。两侧旧记忆除表布局外相同，故[受理](../../lean/Protagonist/Input.lean)、正额度、版本、席序、初见、规范消息与组列检查同支。联合要求显式席号与许可，组宽正确、非全零、列和相符，仅总数零或一可省略。每列保留组内零位，逐列 counts 前缀才等价于整组前缀。未知种类在 readable 拒绝，内部任意消息仍参加完整状态判等。

- more 直接延用旧 trial。auto 追加满足 logOnly 且新旧无冲突才只写 recorded，版本和搜索目标不变。以后追加需同时扩展计划和 recorded。冲突另走 blocked，不从空批推导。LL 字母冲突依赖非空受理列已有手牌且正式首轮唯一双射，空列不强加。
- 实查 open 从空开始，append 仅以旧 saved 作 prior，重启 U。只有每条新史都存在各列和组共同的旧整步切点且该前缀已覆盖，才能只接旧域。一步发布两条可越过中间一条，旧片段也可漏掉同键第二史。不能沿用旧负结论或改深后只补存活叶。
- installGrant 在新计划建空表。owner 的编号来自版本，临查与下一实查可同号，隔离依赖私有表生命周期。temporary 试算后返回旧记忆，版本置空。无效、越界、过期或运行失败均保留旧记忆。即使 work 的前项成功后项失败，也回请求前，不能直接 discard 丢掉旧 trial.delta。协议 commit 与单步 merge 不同。中断恢复只指旧断面重试，无进程崩溃续帧承诺。Scope false 的内部定理不签发授权。

## 2.1–2.2　与分桶稿比对及反例搜索

当前散列取 (w,日志长) 或 (w,日志长,节点号,reprStr l)。拟稿改为 (0,w,日志长,B) 或 (1,w,日志长,B,节点号,L(l))，首项 Nat。按[实际 V](../../lean/Calculus/Value.lean) 的 n、b、key、pair、many、null、just 依次用 UInt64 种子 0 至 6，混入数、布尔、类别及键串、左右摘要、子列摘要、无载荷、子摘要。列表从零按原序折入，L 取 values，B 逐 Event.label 取 L，含所有静默及不可见事件。忽略 Mode、many 的 Kind 和 Ty、null 的 Ty 仅限定位。用值节点和列表 cons、nil 总数为度量，pair、just 到子值、many 到子列、cons 到头或尾均严格减，顺序折叠另按未扫长度下降。普通 hash、mixHash 取固定纯全函数。结构等式代换逐层给等键等摘要，同容量等桶。反向推理无效。即使全常量桶，有限扫描仍按完整键分开，只有成本结论消失。

下列为必须保留的负测及预期，含人为构造的表级输入，不把它们宣称为可达对局。保留[现有 StepCheck](../../lean/audit/joint/reuse/StepCheck.lean) 原样，以下扩展本轮未编码。

|扰动|错误简化的首差及应守结果|
|---|---|
|同串、同盘、同长一条空参 auto 与 draw|新旧定位均可相同。写前者查后者必须缺，再查前者命中。即使均为终点也不能伪造命中|
|同长且相同参数，改变 pick 席序、消息受众、未知种类、after、next、pc 或早期限次|逐项均为异键。仅改 pc 为悬空 resume 可使 ok none 变为错误，证明仅按桶取值会错|
|同节点改 binding、env、discussion、tail，或参数为不同类型 null、不同种类空 many、同名异类别键、交换重复参数位置|异键必须缺。binding.none 配非空值保留“输入形状”错误，再求同键命中同错。完全相同参数互换若值列不变则仍同键|
|换前置空格原串、同键异史、同盘不同资源、早期日志不同而末条相同|原串或状态不同不得共享。静默命中后更深证人仍可追加|
|强制常量桶、扩容、交错插入两种操作、反序 merge、重叠底表及增量|逐键比较 some 与 none、错误文本、票序及未中数，不能用物理遍历序调度|
|同键跨十配对、两相同 U 行、先错后中与先中后错|每次独立交付，前者失败不被后中掩盖，后者提示不访尾，森林仍访两支|
|同时、先后、反序，缺授权、重分旧组、临查同号、失败后重试、零深改正深|拒绝越权及非法追加，合法新目标重验；旧记忆和待办不被试算覆盖，新增深度可发现原先未见者|

**复核边界。** 分桶稿在以上解释下与独立推导一致。其“恰一次”指未中分支的逻辑求值，票还原限有请求的出现位置。现有 Calls 只给串接关系，不能独自证明地址唯一或实际机器计数。本树未带 Lean 4.19 标准库源码，按 StepReuse 中使用的引理界面核对，未独立编译或核查库实现。仍须主调度核签，后续验证实际 Hashable、BEq 与依赖输运、嵌套终止、扩容和枚举引理实例、Lean 全称根与传递公理、真实入口、规范化与投影忠实、负测及等工作量响应、计数、内存和耗时。未证明提速。任何缩键、删日志、换表生命周期、跳边或改变调度都超出此结论，应停改重证。
