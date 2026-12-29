# 制作、行动与结局的交叉复核

先从[原规则 B](../../../facts/text/articles/156717aa7f6b1574.txt)、目录字段和 FAQ 取约束，再与 [F2](../../../docs/math/foundation/config.md)、[F3–F4](../../../docs/math/foundation/state.md)、[G1–G4、G12](../../../docs/math/forward/algebra.md)、[G5–G6、G9、G11](../../../docs/math/forward/flow.md) 比较。以下前提均限定四席和九配置。目录中的规则编码、身份名和牌面文字保持原义。先前的 [deal.md](deal.md)、[finale.md](finale.md) 记录局部式与当时尚缺的可达证明。本次补接实际程序、任意有限可达前缀和反例。

## 制作和轮末的三个首差

|依据|独立条件|反例与修正|
|---|---|---|
|[HSA.R5](../../../facts/data/rules/051fae99eb631f36.json)，FAQ 6e8a80515fa1ea8d、18fd0899c87d37a0、ae10b74fc2198e42|对该规则所给吸血鬼和关键人物的持有者逐对检验异性。复制者按自己的属性承受所复制槽的制作约束。独立追加的另一槽不能代替该项|医生吸血鬼、R7 女学生、R5 男学生或 AI 仍应拒绝。旧存在量词可借 R7 通过。R5 护士或神灵通过。交换为护士吸血鬼、R5 医生及 R7 女学生也通过。见 [CastingConditions.lean](../../Rules/CastingConditions.lean) 的 sexOK|
|[LL.R9](../../../facts/data/rules/d1135a0bcf0976ca.json)、[妹妹](../../../facts/data/characters/2ed9391cac88f2b8.json)，FAQ 38f0aecba2b6b584|两条规则合取。若制作时已有的规则赋予密钥无视友好，妹妹不满足制作限制|固定同一人物选择，对照 R8+R9 拒绝妹妹密钥、R8+R12 允许。仅查印刷特性会漏掉前一项。见 fixedOK|
|AHR.R3，FAQ 129f5ae3bb2b8fbc、57935dbfe6755654|强迫症须为直接获配，唯一来源可由槽反推。复制者另得身份，未直接获配|旧读取只看输入中的显式来源，漏判可省略来源的制作。[Cycle.lean](../../Rules/Cycle.lean) 的 endReason 改读解出的槽。次元转换后槽 1、给 2 密。给原强迫症医生时 J 胜，给护士或模仿犯时 H 胜。三组分别显写、省写，轨迹、各席消息、结果两两相同|

前两项是多条事实的合取推论。用 [review_flow.py](review_flow.py) 的 casting 和 check 重现十组制作和六条全局历史。第一处差异在制作判定或轮末依据，不需要借先前实现作预期。constraints 另核 23 组固定身份、成对约束、复制、当事人与额外槽。appearance 从合法 FS 制作出发走 104 步，核对两轮手下重选、轮初学者与黑猫、转校生到日、临时工死后衍生与神灵到轮。

## F3–F5、F8 的截回、观察与有效选择

1. [PrefixLaws](../../Rules/PrefixLaws.lean) 的 launch 由成功制作给出唯一初态。from_log 按实际日志的标签重演，与原始可达双向等价。domain 使标签成员与存在成功后继等价，空域等价于终局。[History](History.lean) 取实装程序验收这些结论，另取 exact_event 与 record_project、record_past 核对实际单步追加的标签、后态、输出和逐席投影。
2. [ReviewPrefix](ReviewPrefix.lean) 以 sealed_inputs 检查初见用到的八个公式及调用。其当前读取只含模组、谈话开关、轮数、日数、决战选项、预定表。first 由这些字段不可写推出任意前进不改变协议初见。secret 核对装配中的 F4.秘密许可 仅对 J 为真，private_config 在固定状态和非 J 时消去整份秘密输入，silent 证明一步无该席消息时观察不增。
3. exact_cut 对任意原始可达前缀和任意有效截点，重演该点并保留其前各席每个长度的真实 Protocol.view。截回后接任意标签列，与从初态重演该前缀再接此列等值。有效选择与有效步也只取截回的状态。same_trace 证明同一制作下相同完整标签列确定全状态，因而确定后续、全部逐席观察、有效域及 StateView.read。后者的 read_append 把两段连续折叠化为一次完整日志折叠。此处仅使用 F5 全记录方案，没有删去历史字段。
4. [review_scenarios.py](review_scenarios.py) 对九配置开局逐席核对秘密、首队长与商议，翻开前后和截回重放均有断言。[friendly_policy.py](friendly_policy.py) 与 [review_abilities.py](review_abilities.py) 比较手动拒绝和必定拒绝、交叉改选。相同的三位主人公观察不能推出 J 的秘密决策等价。实际检验数据和条件见[能力复核](review-abilities.md)。

## F4 的实例、观察和先后

- 暗置公开的是原主、位置、背面。固定 J 三个落点，取两组三种面值及每组全部六种配对。hidden 检验三位主人公的完整观察逐席相等，J 各见对应配对。差分先取键的规范集合，不能让暗牌表内次序编码面值。
- [UP主](../../../facts/data/characters/6ede728967268773.json) 的转附只需选择接收者。FAQ cac6367853964268、fc5f195f0549f080 及 MZ FAQ f7b0ec2df7478572、6ed71ac7f1321a0a、9e854b77d03027e2 按所在卡和附着数量生效。HSA 对旧牌解绑还需保持批前对应，不能用当前持有者反推旧位。LL 字母另取私有分配。对非字母同类同位两张交换序号，持有数、接收资格、当前作用和后续回库存的数目均不变。回库存不删除映射，后续新号仍取历史长度加一。保留内部一张代表即可。多轨新建仅临时工和临时工？有共同预定入口，按原卡、衍生卡排列。教主重复分段，其他来源独立提交。
- ex_relay 在 MZ 两天里经伪装自杀和 UP主令小女孩附两张。原第 93 步出现分别以 1、2 标识的两条转附，第 99 步选择者的私报也带序号。修复后第 93 步仅放弃或转给女学生，原两条带号标签均拒绝。第 99 步只转一张，私报只见女学生，其余三席只见盘面。放弃分支两张都留原处。
- [ReviewCards](ReviewCards.lean) 的 twins 在临时工两轨同时伪装自杀的局部入口放入一个旧库存位。所在表两种排列均得库存、临时工、临时工？三项，且主人公不得再置于新附着卡。marks 验证 LL 医院事故死亡标志并入旧集且重叠只计一次，四人与五人分别进入九强制与锁胜。主死与关键人物同批死亡后，四席同见盘面与主死成组，死时失败只登记，轮末没有独立依据时不补报。
- [ReviewScenarios 的 publicDeaths](ReviewScenarios.lean#L68) 用 FS 医院事故对照零项、单项和多项现象。仅切换医生是否为关键人物，分别核对有无独立轮末条件时的三席完整公示。军人保护使主死未成立时仍报失败一次。见 [F4 同批公示](../../../docs/math/foundation/state.md#同批公示)。
- [ReviewFailure](ReviewFailure.lean) 检查可同时读取 askFailure 与死亡请求的任意提交。对声明式的各表项、查找及两条实际入边核验后，reachable 在任意可达的该点得到死亡请求空袋或失败位为假。这里没有把不可达的双请求状态当成有效提交。其他提交的主死和失败由各自单独的写点产生，死时触发是后继提交。

## G2–G3 的申请和实量

- 位置依据所选制作域，死亡和移除单列。实体、版图、远方和视作位置分别代入 [Deal](../../tests/Deal.lean)、[DeathArea](../../tests/DeathArea.lean) 与 [DeathFlow](../../tests/DeathFlow.lean)。死亡与保护先在同一盘决定实际请求，再按重数消耗护及登记死者，复核从者替代、军人、LL 版图修正和区域请求。死亡置换和来源号另见[事件次序复核](events-order.md)。
- [ReviewTransfer](ReviewTransfer.lean) 的 generated 由任意实际 GameReach 及成功一步得到真实正规形、绑定、Ledger.Generated 与后继库存。按 [RequestGraph](../../Rules/RequestGraph.lean) 分流至清空、隐式、直接、五强制、任意及友好提交。前盘范围及库存从真实可达推出。全局护卫总数至多一枚，版图密不超过三，实物键单值由 [ReachableInvariant](../../Rules/ReachableInvariant.lean) 取出。
- [既有规则裁定第 18 行](../../../facts/text/references/e0c74efbf4909132.txt#L18) 规定御神木与心理医生涉及同一枚不安时该枚消失。这一口径来自 Lloyd 整理。按 G3 推导，令原格枚数为 n，其他普通扣数为 d，御神木计划转一枚，实际可转 min(n∸d,1)。本批新增未计入余额。[ReviewTransfer](ReviewTransfer.lean) 的 reachable 先对实际在场表证御神木至多一个，再对各因子、积、相容筛选和选入后的 jointChoice 按重数计数，同时有加扣的项至多一个。transfers 另从实际写入恢复 tokens、jointChoice、removes、adds，证明全为普通项，或仅一个同种一枚转移，且实际两列满足上述收支等式。这里用 [any_order](../../Finite/StockTransferLaw.lean) 只在证明内重排，不改程序提交次序。
- [EventsResources](../../tests/EventsResources.lean) 的 16 例对照原格一、二、三枚，零至两个心理医生，逆序来源及护卫。撤去余额检查的负测在不安一枚且一名医生时错误地给护士一枚。规则结果是两处都零。

## G4–G6、G12 的阶段与牌

- B67–74、120–159、318–405 以及[行动牌目录](../../../facts/data/actions)给出 H 八种基础、AHR 增补与希望，J 九种基础（不安+1 有两张）、AHR 增补与绝望，共 21 个持有方与牌种。[ReviewCards.lean](ReviewCards.lean) 的 cases21 逐行独立列明。single 对每行检查暗时无明牌、翻开、移动、加、扣和回收。joint 检十组有效禁止、四组方向、禁密不挡绝望、版图单希零变化仍全体除外。gifts 对三项超越世界线各取第 1–4 轮，另验上轮存在、生死、当前候场、友加希、叙述者阈值及多来源同时授牌。最大合成盘核对 3×10+12 个不同实例，包含 J 的第二张不安+1。
- gifts 还核对四次公开授予与四次手牌私报的逐项内容及到期位清除。sense 对比 WM、MC、AHR、FS 的复槽，代入第一日槽零、一、四和第二日，队长选取、放弃、越权均有断言。targets 验四席排除幻想、J 排除狼人和预言家、主人公按禁置位与当前附着交集排除。special 用平民和两种旅者对比两地禁友效应，另对大人物实区、领地和另一邪教徒检查六个联合选择。禁友直接放到幻想仅用于代入旅者判据，不构成合法放置。
- [Deal.lean](../../tests/Deal.lean) 另验九配置首轮、连续两日、原主与编号、落点互斥、WM 槽 2/3、邪教徒、旅者、单希再授与多希改友。[ReviewScenarios.lean](ReviewScenarios.lean) 的 lockAndJoint 验两名代理的同步积和选择者私报。局部代入只测试指定公式及组合。
- [ReviewFlow.lean](ReviewFlow.lean) 的 place 对任意成功初始化、任意实际可达前缀、J 或三名放置者的当前地址，给出非空合法域并证明每个标签归属等价于存在实际成功后继。所用 Installed.placement_progress 从发牌及牌区写入保持普通手牌与版图余量，调用者无需另交下界。reachable_modes 同时覆盖实际图其余非终局节点和审阅后进展。
- [RosterRoles](../../Rules/RosterRoles.lean)、[RosterHand](../../Rules/RosterHand.lean)、[RosterPlacement](../../Rules/RosterPlacement.lean) 将角色、手下初区和两次复原的位置唯一性接回真实历史。[FlowRequests](../../Rules/FlowRequests.lean) 的 flow_issued 约束轮初强制、日初、行动增加的请求格及无护。 [PowerRequests](../../Rules/PowerRequests.lean) 的 power_ready 在全程实体范围及前盘库存前提下覆盖五提交和任意提交。来源经同步积、声明或移动提取，含御神木、叙述者。护转移必须有同类旧格和可扣库存。这些结论描述请求约束，总库存保持另依整局归纳。

## G9、G11 的出口、资格、余题

1. 从 [FinaleRound](../../Rules/FinaleRound.lean) 取得真实日志控制带与无嵌套返回帧。entrances 对每个可达后缀限定前驱。整组推理只从分流进入，决战准备只从商议、分流或整组推理进入，答题只从准备或判定进入，判定只从答题进入。
2. qualifications 归纳实际提交，给出同局严格在前的商议或分流状态。前者资格是 H，后者等于该盘的 H 去除 LL.背叛。结果无重、非空且为 H 的子列。整组推理另须满足 Deducer。stable 证明这些地址的任何成功步均不再改资格，包括终局一步。
3. question_bound 从实际 G9.题键 调到 F2.f₀ 和 F2.复制。每张制作卡生成单题或表里两题。制作卡键不重复，逐卡输出互不相交，故总数恰为制作张数加双面张数，未答子列也无重。totals 在所有答题、判定前缀给出余题正且不超过该数。selected 保留题数且所答键确在余题中，shrinking_questions 保证判定后若再入答题则严格减少。skip_exact 对任意成功求得题表的盘直接化简无题胜者，余题为空给锁定资格，否则无即时胜者。此式不要求空制作可达。
4. 决战清盘按 B487–534 和 G9 取有效期。旧版把小女孩解除禁行带进答题。[Flow](../../Rules/Flow.lean) 的 retire 和 [Round](../../Rules/Round.lean) 的 retireEffects 清活动修正及延迟任务。duel 第 65 步核对撤销禁行解除、保留本轮手下神社初区、已用记录、资格与轮末快照，答完及错答分支胜者相反。
5. last_day 第 62 步检查末日密钥仅一次主人公死亡，BCA 下 C 正确独胜，错误则原两席继续。拒绝三席越权和重复回答。改变日轮上限后，次日 J 限一张，次轮恢复三张，原字母不重抽。immediate 在第 53 步验证银色子弹跳过 8、9，队长不换。仅有立即结束，仍经过轮末、奖励、快照、分流并判 H 胜。
6. [Finale](../../tests/Finale.lean) 与 [FinaleRound](../../tests/FinaleRound.lean) 覆盖九配置题键、FS 36 个首答、连续答完、AHR 表里、BTX+ 双解、LL 字母与 C 整组。ReviewScenarios 的 route 覆盖 32 个失败、余轮、开关与 WM 槽边界组合。lockAndJoint 验证 LL.B 锁胜后无继续边。局部盘与完整历史分列。

## 复跑

在 lean 目录使用与当前源码一致的 Lean 依赖及 algebra.exe。统一构建由总验收执行。2026-12-26 的复跑使用 SHA256 前缀 9186e1269e 的程序，review_flow.py 与 review_scenarios.py 均通过。

```powershell
lake env lean audit/algebra/ReviewFlow.lean
lake env lean audit/algebra/History.lean
lake env lean audit/algebra/ReviewPrefix.lean
lake env lean audit/algebra/ReviewFailure.lean
lake env lean audit/algebra/ReviewTransfer.lean
lake env lean --run audit/algebra/ReviewCards.lean
python -B -X utf8 audit/algebra/review_flow.py
python -B -X utf8 audit/algebra/review_scenarios.py
lake env lean --run tests/EventsResources.lean
lake env lean --run tests/DeathArea.lean
lake env lean --run tests/Deal.lean
lake env lean --run tests/Finale.lean
lake env lean --run tests/FinaleRound.lean
lake env lean --run tests/DeathFlow.lean
lake env lean --run audit/algebra/ReviewScenarios.lean
```

ReviewFlow.lean 的 16 次传递依赖检查以及 ReviewPrefix、ReviewFailure、ReviewTransfer 新增的 10 次检查仅出现 propext、Classical.choice、Quot.sound 的子集。逐键关系见 [link_flow.py](link_flow.py)，逐键见证见 [witness_flow.py](witness_flow.py)。以上统计说明已复核的可达定理、局部代入和完整轨迹范围，未以有限样例推断任意局结果。
