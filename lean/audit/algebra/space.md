# 组合证明与复核

## 有限域

在 lean 目录以项目固定的 Lean 4.19.0 执行下列命令。

```powershell
lake build Space.Binding
lake env lean --run tests/SpaceDomain.lean
```

[数学对照](../../../docs/math/forward/algebra.md) 为 G4、G12，以及 [Q3 交互代入](../../../docs/math/coverage/audit.md)。基数表示按序枚举的行数。互斥和在分支相交时先以 `Domain.tag` 标注，分支号相异则 `tag_disjoint` 排除同标签两义。有限集中组合与单射一律按首现去重。序列积和已给行表保序保重。

|定义与证明|核对方式|
|---|---|
|[Factors](../../Space/Factors.lean) 中 `mem_selections`、`mem_injections`|分别对原名单和所取长度归纳，证明成员恰为定长子列、定长且无重复的取值。杨辉三角给出保序子列的块宽，下降阶乘给出单射的块宽，均对任意自然数索引证明与完整展开一致。|
|[Grid](../../Space/Grid.lean) 中 `fits_iff`、`power_iff`、`wordAt_eq`|逐列取积，空列与零列分开。定长词以右列为低位。空字母表只在长度零时含空元组。|
|[Domain](../../Space/Domain.lean) 中 `accepts_iff`、`card_eq`、`nth_eq`|对显式行、组合、单射、列积、定长词、拼接积、有序并和筛选分别归纳。拼接积按所有切分判断成员，兼容变长元组。筛选按原序扫描，遇到所需行停止，不将测试函数作为表达数据。|
|`page_eq`、`page_join`、`page_all`、`nth_none_iff`|页等于先丢弃偏移再取定长，连续两页拼接等于合页，基数后均无行。只请求域中标签，不构造任何后继。|
|[Binding](../../Space/Binding.lean) 中 `placement`、`empty_modes`、`request_nonempty`、`extend_iff`|元素互异和数量足够时，两个前缀见证放置域非空。强制无目标为空段，非必选首项无目标从菜单移除，明示可放弃另加标志。唯一目标保留请求。续段只接受重新生成域中的值。|
|`authorized_iff`、`private_iff`、`deliver_iff`|逐坐标要求填入组与指定组一致，值元组属于完整相容域。投影只包含填入组或额外可见席收到的值。缺填或越权无输出。|

2026-12-26 12:31 的 [独立代入](../../tests/SpaceDomain.lean) 检查 14 种域、六种双射、同目标约束 729→81、四席投影、交换填写者、缺值、重选旧目标、重复落点和 2^192 首末及越界页。Lean 解释执行中，超大域首末页、越界及首项筛选一组为 16.1151 ms。抽查的定理只依赖 propext、Classical.choice、Quot.sound 中的公理。此处仅核验域运算，7.6 的完整程序性能、重放及自动补步另验。相容域 729→81 为独立局部计算，尚不证明三日历史可达。

## 冻结、提交与资源

```powershell
lake build Space.Exchange
lake env lean --run tests/SpaceSubmission.lean
```

[Plan](../../Space/Plan.lean) 的 `allocation` 是六个 [E](../../Calculus/Syntax.lean) 值，执行时均由 [Rule.eval](../../Calculus/Eval.lean) 读取自然数坐标。Plan 以参数传给 `submit`。传入方负责把声明的数值键、可写值域、限额组及请求绑定到经审规则，替代、防止和移动限制应先在各自表达中处理。这里不读取游戏名称或实体编号。

|式|参数次序|G3 代入|
|---|---|---|
|available|库存、已占用|自然数减法，负值取零|
|permitted|不同去向数、总请求数、可用量|去向数 ≤ 1 或总请求数 ≤ 可用量|
|transfer|可用量、合计同向请求数|取小|
|credit|本次请求上界、共享容量、批前占用|以批前余量缩小上界|
|close|可用量、实际转出、实际转入、实际新增|先扣转出再累加入账|
|cap|合计、单元上限|取小，未声明上限则保留合计|

[Resource](../../Space/Resource.lean) 是独立数学对照。`debit_bound` 用去向数与合计需求推出所有实际转出量之和 ≤ 可用量。`add_mass`、`permutation_mass` 按每个值的重数求和，证明袋相加与置换性质。实际 [Allocate](../../Space/Allocate.lean) 逐行调用六个表达并先算完所有行。其 `calculate_iff` 将求值与对照式连通，算术判据只含批前数值、请求与上界。局部封顶不消除异地竞争。

[Submission](../../Space/Submission.lean) 按来源行冻结，提交号和声明号相互独立。每行可发多项，来源行本身不可重复。每个请求必须有来源和合法键。赋值同键同值时只覆盖一次。[Exchange](../../Space/Exchange.lean) 的 `origin_perm` 从来源行的置换推出提交成功边一致，`groups_bounded` 由成功提交推出每个共享上限成立。来源号登记、重复提交拒绝见 `transact` 及 `replay_rejected`。此层的冻结等式约束整个传入池，正式状态中其余被读取字段的冻结对应还须由调用处证明。

2026-12-26 12:41 [代入及负测](../../tests/SpaceSubmission.lean) 通过。两个来源同键赋相同值保留两份来源，异值拒绝。可用量 1 时两处各转 1 拒绝，同去向只转 1。先占用唯一资源后转移为 0，同批转入不能再转出。共享上限 1 时不同位置各新增 1 拒绝。重复号、旧冻结、无来源、无权限、伪类型和冲突等用例均被检出。仅在实验计划中把 available 换成 x，唯一资源从转出 0 变为 1，其他执行代码不变。该变异不由原六式证明覆盖。检查 `frozen_progress`、`submit_iff`、`origin_perm`、`groups_bounded`、`debit_bound` 只见上述三个基础公理。

## 即时、到期和完成

```powershell
lake build Space.Completion
lake env lean --run tests/SpaceCompletion.lean
```

[Clock](../../Space/Clock.lean) 的 `Registry.Good` 要求来源已经分配、登记键唯一、已完成或已中断的来源号唯一、未执行延迟任务均未过期。时间坐标由调用处按规则时点严格排序。在某时点只能登记更晚的延迟，不可越过仍待处理的时点。取到期项时同时删除所有到期项，冻结地址与环境按原值保留。`due_conservation` 证明取出列表与未取出列表组成原袋，`due_good` 证明剩余任务严格晚于当前时点，`due_exhausted` 证明再次取出为空。

[Trigger](../../Space/Trigger.lean) 的 `Registry.collect` 依触发实例键先标记全部可发信号，返回本次新信号及已标记的表。`collected_once` 证明本批无重复，旧项不会重发。场景调用方须保证同一键只对应同一地址和环境，并按规范声明顺序传入。信号分支所需下降量由调用者另证。

[Tail](../../Space/Tail.lean) 先决定锁胜、中断或通常后继，再收齐各来源尾。没有余段者在锁胜和中断下仍完成，有余段者在中断时只登记中断。两种处理都不允许重复登记，未截断的余段保留环境及来源号。[Completion](../../Space/Completion.lean) 先全部记账，再将新完成触发交给同一收集操作。`finish_good` 从来源已分配、登记表合法推出存在结果、来源与时间约束保持、完成触发无重且均为已登记的新键。目标中不假设成功返回。`inline_one` 展开恰好一个新触发，`cut_no_completion` 展开未完的来源。

2026-12-26 12:47 [复核](../../tests/SpaceCompletion.lean) 通过。模拟同批双死亡信号、同实例二次登记、先取出两个相同任务并留下一项更晚任务、同刻自排被拒、已锁胜时的即时后续、短列完成而长列截断、单个内联触发和重复返回。核对的九个定理只见 propext 和 Quot.sound。这里的 `Addr` 由自然数地址与冻结环境参数化，实际规则包仍须检查地址、触发匹配、库存与时点的来源。

## 自动开销及证明依赖

```powershell
lake build Space.CostTrigger
lake env lean --run tests/SpaceCost.lean
```

[Cost](../../Space/Cost.lean) 对 [Control.Block](../../Calculus/Control.lean) 和真实 Work 栈定义自然数代价。每份合法制作允许使用各自的有限阶段列表及实际遍历上界，不共享轮日上限。地址表叶在前，`derive` 遇未知子地址、自环、循环或重键返回原地址。`compile` 还要在最终表上复核每个子地址和权重等式。每地址的自动边代价是 1 加本边可能产生的后续上界。这里的 1 对应这一步本身。

- 空后续为 0。顺序和同点多来源求和。互斥路径取最大。有限遍历乘次数上界。调用须另计一次返回工作及正常、中断两帧代价之最大者。等待声明、响应或抽取是本自动段的边界。
- `block_push` 对四种 Block 归纳，给出入栈后增加的精确代价。`Produces` 对照新入栈项与展开形状，允许绑定值变化，必须保留工作种类、地址、来源顺序及两条返回地址。预算有赖于形状，若形状依赖实参则须给出覆盖所有可能分支的上界。
- [CostTrigger](../../Space/CostTrigger.lean) 的 `collect_count` 及 `triggers` 从候选数界推出即时触发预算，含单个触发。`due_cost` 根据到期先取出及袋守恒，推出到期展开加尚未到期的余量不超过原预留量。跨阶段新登记的任务须纳入未来阶段的上界。
- [CostProof](../../Space/CostProof.lean) 的 `futureCost` 为每个剩余入口预留一次切换和其最大自动工作量。阶段跳过一段入口时原剩余代价只会增加。当前栈权与剩余入口代价之和为 `rank`。下列关系是归纳证据，不在执行时删边。

```text
compile → checked ───────────────────────┐
Block.push → block_push → produced_bound ─┴→ frame_decreases → group_bound
                         ↑                     ↓                 ↓
collect_count → triggers │                local_decreases ←──────┘
due_conservation → due_cost               ↓
阶段剩余序列 → skip_bound ──────────────→ decreases → no_infinite_auto
```

2026-12-26 12:54 [结构负测](../../tests/SpaceCost.lean) 从顺序、批、调用、分支及遍历算出 1、1、6、20。自环、两项相互依赖、重复、失去中断地址、同刻自排和篡改叶代价均失败。选择边重新进入自动拒绝后可返回声明点，40 个声明及拒绝记录保留。该测试为结构对照。七个抽查定理公理只有 propext、Quot.sound。全域 `reachable_descent` 还要在最终程序对每条实际自动边构造 `Auto` 见证，尤其是绑定有变化时的次数界、内联后续、到期重排及阶段剩余列表。

## 实际机器的自动边与补步

`lake build Space.CostExpand Space.CostTrace Rules.FinaleReach` 后执行 `lake env lean --run tests/SpaceCostMachine.lean`。同址两个不同的自动守卫和一个玩家输入守卫并存，两个自动出口分别为结束与压入一帧。最大静态代价为 2，调用入口为 5。40 次选择重新声明再选择结束时，实际历史为 123 步。逐项显式重放与补步的完整状态相同，错误选择在第 2 个自动步之后被拒绝。将带假守卫的同址自动分支指回入口，认证与补步均拒绝，防止只查第一个分支。此处构造的是刻意错误的反例副本。

`Space.CostEdges` 从真实 `Machine.resolve` 提取候选节点及守卫，从 `Machine.execute` 提取唯一命中的程序出口和实际 `transfer`。前置补丁、正式补丁、分席发布共用同一个证明。`Space.CostMachine.machine_descent` 对静态自动图认证通过的任意程序、任意状态、每条真实自动边给出 `stateRank` 的严格下降，无可达性限制。`no_infinite_machine_auto` 由此排除无限纯自动流。独立于整场有效路径是否有限。图排序按所有自动分支汇总依赖，选择与抽取标记自动段边界。

`Space.CostExpand.expandCertified` 以剩余显式输入数和自动秩的字典序良基递归。秩只供 Lean 终止证明使用。结果同时携带显式重放精确到达、去掉所有自动标签还原外部输入、终态不再等待自动标签三项证明。自动步只能插入 `.auto []`。测试中的 `#print axioms` 仅列 Lean 标准的 propext、Classical.choice、Quot.sound。

`Space.CostTrace.reach_tape` 由 `Machine.Reach` 投影每次实际退出、标签种类、前驱与完整事件。`Rules.FinaleReach.control_prefix` 从 `Flow.beginGame` 导出初态，无附加筛选。`launch_previous` 对开局和决战的基础装配证明逐地址前驱及空栈。空扩展缺少轮初强制入口，此处仅声称已存在的逐步前缀性质，后续全图须另行验证。

## 静态检查、合法域与真实执行

`lake build Space.SafetyExact Rules.FinaleRound` 后运行 `lake env lean --run tests/SpaceSafety.lean`。证明只使用 Lean 标准公理。下列结果以实际 `Calculus` 中的函数为对象。

1. `SafetyValue`、`SafetyOps` 证明规范集合和袋排序幂等，全部一元和二元运算只要类型检查通过、实参具有对应类型与规范性，就返回同类型规范值。
2. `SafetyEval.eval_total` 对表达及闭合库归纳，涵盖向前引用、绑定、条件、折叠所有迭代。`SafetySnapshot.complete_reads` 从字段覆盖推出受限视图的实际读取；`install_total` 从可写、规范值和本批键互异推出安装成功。
3. `SafetyVerify.verify_checked` 从真实程序静态核验提取每个节点、两个写入层、消息、控制地址和各出口的实际检查。`SafetyOffer.offer_total` 对自动、选择、抽取、定长词、选取与单射的积逐项证明有限域生成和所有成员的实际代入。域可为空，决策者可为空，故其非空性仍须另证。
4. `SafetyPatch.patch_total` 与 `publish_total` 证明前置写入、正式写入及分席发布实际成功。`reach_complete` 只要求初态对模式字段的规范值覆盖，对每条真实边保留覆盖，连同冻结值及全部事件的写后行，不需归纳假设以外的游戏条件。
5. `SafetyGuard`、`SafetyProgress` 和 `SafetyExact.reachable_iff` 将以下两个命题证明为等价。量化为任意静态核验通过的程序、完整初态及任一实际可达状态。其一为 `enabled` 返回非空标签列，每一标签是成员当且仅当有真实 `Machine.step` 后继。其二为首帧可运行、同址真守卫恰一个、决策者非空、域基数正，且每个输入的真出口恰一个，弹栈有续点、返回有恢复帧、结束有胜者。两处代入存在性由类型定理先得，没有以某一步成功为假设。`exact_event` 还推出后继及消息唯一、日志恰追加一项和逐席投影。`Machine.exclusive`、`illegal`、`terminal` 分别处理模式互斥、非法标签与终局。
6. 负测中，将合法域固定成 0、1 并保留 0 成功。仅改 1 对应的出口为空、胜者为空、缺恢复帧、弹空栈或两不同结果，五例均通过静态检查，且仍有完全相同的非空输入域，实际执行均拒绝 1。另测空域、空决策者、同址守卫冲突、方式和席位冒用、错类型前置写入、缺地址及缺字段。证实单有静态通过或单有某个成功标签都不足以替代上述动态义务。

逐配置证明仍须从真实初态推导其字段覆盖，并对每个可达非终局证明动态义务，随后才可推出 `reachable_progress`。此项不能由通用等价单独替代。`Rules.FinaleRound.round_previous` 已从实际开局和每条可达边导出首队长、轮前、手下初区、LL 抽取、商议、复原、轮初强制、整组推理、决战准备、答题、判定的前驱和模式，允许分流后的合法跨轮路径。
