# G7 友好与 K 的局部核对

## 2026-12-26 13 时 49 分复盘

本地最近两次读取从 13 时 46 分 31 秒到 13 时 49 分 29 秒，13 时 48 分 57 秒的节点在测试结果汇总后补记。目标是从同一份 K 生成声明和回应，在统一阶段程序里用真实响应、次数和后置效果检验。上次以来新增 Rules/Friendly*.lean 与 tests/Friendly.lean。原样复跑命令如下。

```powershell
lake build Rules.Round
lake env lean --run tests/Friendly.lean
```

表查 37 张卡，46 个序号，参数组按卡号逐项覆盖且不重。测试中的动态盘由样例制作初始化后替换名册、位置、筹码等分量，属于局部代入。调用 Round.program 的 Machine.step，由六友好开始并返回该选择点，学者从 31 清筹再到 30 或 32 各 9 步，妹妹内调医生抵达两个完成点共 15 步。普通和必定拒绝均不耗次，甲乙后原始域仍有甲，可接受并正确记次。WM 首次拒绝 29 到 30 即登记，独立目标可到 31，原始重放可再到 32。

第一次接受刑警的局部测试只替换在场和身份，遗漏制作名册中的刑警，导致按实体域解码找不到目标。按相同断言补齐名册后通过。此例没有发现新增无限候选。静态代价按地址保守检查，妹妹内调后另给外层完成与触发地址，两处引用相同的完成表达。认证不依赖猜测恢复标志的值。验证时曾见七调用未接，需在 G8 拼装完成后核查。尚缺 46 项逐项发起与结果、完成触发的系统测试及可达归纳，不能以局部轨迹替代。下一项检验是让每个 K 键都从同一声明和结算式通过或给出反例，下次累计检查到 14 时 18 分 57 秒。

数学稿 cards.md 明列仙人非事件达限阈值 0，程序旧式 Friendly.parameters 使用制作附参 X。G7 采用前者，仙人复活时仍读取 X。回收许可依手中原主检查“已用”，不读除外。御神木的移交另取日限，非友好声明。原始域和有效域分别是 G7.第六阶段及 G7.有效第六阶段，巫师有独立升槽投影。有效重试键包含席、发动卡、能力号、区域、所有已锁定的后段参数与首段值。保留真实槽，重试依据由项目裁定.有效声明读取。

## 分项实跑

在 lean 下执行 `lake env lean --run tests/Friendly.lean matrix`，再以 `special` 和 `precision` 替换末项。矩阵由原卡阈值表逐项发起，独立写出输入选择和效果断言。全部 46 项的声明、第一步、后续与返回共 393 步，含 AI 调用、妹妹、仙人、异界人、UP 主。第一次小女孩移动代入从未解除禁行的局部盘出发，按规则被拦截。改用在学校、已发动取消禁行者再核对第二项，原卡限制不变。

特殊情况通过巫师原始与有效域、童谣触发前先保护、提线木偶与耗护、爱丽丝、LL.B 第六次沟通先锁、先有关键人物希望时压制、御神木移交。非字母 EX 沿序列以一为首号，转附保号，取下及过轮复原填库存原位。F4 过滤库存。独立投影核对再次取相同下标，第三号移动不影响第二号。

精度核查发现仅按成功次序切换拒绝条件会让无关学者清筹也解锁。现从实际边后行重取同轮、日、阶段的可见情况，拒绝序号仅定位该条边。包含声明涉及的卡和目标的实筹、位置、生死及附着，刑警护卫检查另含全场护卫，移动时含相应禁行、锁定与封锁。没有幕后无视分类、总步数或版本号。学者 30→29 后可重试。31→30 后，指向刑警自己的无关请求仍排除，指向清筹学者的请求已发生相关目标改变而恢复。原始重放仍可升至 31。

## 2026-12-26 14 时 18 分 58 秒复盘

本次从合法制作到独立原生程序验证原始与有效选择。运行 `lake build algebra` 后执行 `python -B audit/algebra/friendly_policy.py`，程序在临时目录以独立副本接收协议请求。14 时 17 分原生文件摘要前八位 d1d30769，通过 WM 6 人普通和必定、7 人、12 人各 133 步，前缀 37 步，每个拒绝 3 步。核对标签、有效域、分页、四席消息、前缀截回和原始重放。完成拒绝条件的版本号与实际历史两种办法在学者双目标例下的对比，选择按边后投影重算。初次将军人起点置都市被制作校验拒绝，现已修正为医院。未见新增无限候选。尚需跨轮、纯升槽和自动上升见证以及 7.8、7.9 的可达证明。下一项检验为同一真实前缀进入次轮后有无记错 EX 与越界重试。下次累计检查 14 时 48 分 57 秒。

## 4.7 独立程序核验索引

2026-12-26 14 时 40 分，独立副本 SHA-256 为 `51c318decc0efe85616bd27e4608cbf91662ac25a908a10f9eb49041b8a4300d`。在 lean 目录复跑。

```powershell
lake build algebra Finite.Visits Finite.Review Finite.Preservation
lake env lean --run tests/FiniteRetry.lean
python -B audit/algebra/friendly_policy.py
```

[独立脚本](friendly_policy.py) 从合法 F2 制作进入原生协议，使用独立临时目录，不接触旧求值器。所有程序内断言均通过。

|场景|证据|
|---|---|
|刑警保护甲乙甲|FS.R1 主谋与 FS.R2 邪教徒两种分配，三天以友 +2、+2、+1 达阈值 5。第三天队长 2 分别保护自身、职员，再声明自身。前两人均被拒后只留结束。退回首项前改选职员则自身恢复。原始三次公告照旧，三主人公后缀相同，J 的普通拒绝是独立响应|
|临界及改选|WM 6、7、12 人。37 步到声明，32 次三步拒绝共 133 边。对照 domain、effective、effectivePage、step、expand、state、observe 与 replay。29→30 立即记录，30 起同条件排除，原始域仍有，完整真实槽到 32。六人两种无视下主人公三席的完整观察一致，剧作家不同|
|独立附带上升|12 人在 30 后换目标班长、大小姐，连续独立到 31 和 32。普通与必定各复现一次。保留接受和拒绝两项，后一目标的响应也可执行，四席都见两次真实上升。只因当前值高就删除拒绝会被菜单相等断言检出|
|学者与巫师|7、12 人学者在 29 升到 30，清实筹并计次。30→29 与 31→30 产生不同菜单并各自重放。令学者为巫师，核对调至 29 后可主动加槽，调至 30 后只可放弃，原始加槽仍可升至 31。角色技能中的独立清筹依然保留。该纯主动分支按原规则由队长决策，J 的普通拒绝是独立声明的合法响应。两席的纯升槽判据另由 FiniteRetry 直接同输验证|
|强制上升|7、12 人第二天让护士达 4 不安，自动发生发现，后续目击者死亡。30→31→32 全部自动，逐边核对 raises、实值、四席、死亡和重放|
|跨轮和发狂|首轮神社密 2 与 EX=1 触发失败，下一轮复原仍有 EX=1。改走真实 31 后达日末发狂，奖励放弃，轮末快照 31，跳过余轮，决战清盘为 0|

[重试证明与变异索引](retry.md) 逐项列出复跑目标。[Budget](../../Finite/Budget.lean) 的 refusal_decreases、completion_decreases 及 [Visits](../../Finite/Visits.lean) 的 visits_finite 允许任何成功消耗槽后的重置。删除限制的副本由 Counterexample.infinite 和 reject_rank 给出可无限重试与无良基秩，原生 raw 保留任意可表达的真实拒绝前缀。32 次原生核验只作跨界反例，不作为无限证明。仍须把全部实际返回对应到预算的两种下降，才可完成整局 7.8 和 7.9。

## 2026-12-26 14 时 48 分 57 秒复盘

独立 Q3 三日重演中，直接进入复活造成第 139 步缺续行，复活后也少两步。对照同一例，现先续行、再处理目标与提交，完成另立来源并有提交和尾。所有有后段的友好共同使用这一安排，普通无后段完成直接步尾。新二进制摘要前十二位 9a13c7735693，交叉复算 151 步及 81 个后继全部相合，四席观测无首差。所有新节点及根已通过局部结构检查。没有新增无限候选。尚需完成 46 项逐卡重验、学者和巫师逐帧交叉比对。[真实筛选表达证明](../../Rules/FriendlyProof.lean) 初步完成 fieldsOf、keep 对序列保序，下一项是接逐声明判定与菜单完整性。不以样例替代 7.8 和 7.9，下一次累计检查 15 时 18 分 57 秒。

## 带后续的帧与审阅

从 lean 运行 `lake env lean --run audit/algebra/friendly_frames.lean`。这是隔离的旧对照输入，只核对帧数。女学生 7、情报商和 UP 主及忍者替换 12、仙人和学者 14、AI 15、妹妹 17。两台独立程序以合法 WM 制作进入学者兼巫师，学者上升后巫师加槽，17 步逐边标签和消息相同。最初 AI 多占一帧，改为续行同时写调用名，调用和其它续行保持旧步点。14 时 56 分重建后全矩阵 364 步，即四十项各 7 步与六项 17、15、12、12、14、14。忍者另在 special 校验。锁胜后直达任意步尾。原始与有效域脚本已按巫师批次区分选取时点与提交时点。

从 lean 运行 `lake build Rules.FriendlyReview Rules.FriendlyProgressRoute`。

* [FriendlyProof](../../Rules/FriendlyProof.lean) 用实际 fold 求值导出筛选加投影完整有序。
* [FriendlyExact](../../Rules/FriendlyExact.lean) 的 one_test、select_exact、projected_exact 把候选项接至读出的真实槽、模组、参数和每一历史行，说明检查前缀条件和直接保留分支与独立排除判据一致。wizard_both 说明放弃常在及主动升槽限值。six_both、six_order 保留树与结束并按原序筛选。
* [FriendlyReview](../../Rules/FriendlyReview.lean) 直接核验完整程序中六个 locate 链。enabled_six 和 enabled_wizard 接至 Machine.effective。contained、returned 从原始进展推出审阅后每个保留标签有后继。unchanged_edges 直接给出所有其它点原始与审阅关系相同。尚需把逐项输入、原始树与审阅树一致、各状态进展等前提从可达性给出。
* [FriendlyProgressRoute](../../Rules/FriendlyProgressRoute.lean) 的 connect_first 证明任意长度逐级取补路径有唯一出口，decided_three 处理三守卫，sixPositive 与 replyPositive 证明六菜单及拒绝回复不空，不附加玩家退出假设。

## 2026-12-26 15 时 19 分 00 秒复盘

同一 AI 公开名调用前缀的两种方案已经核清，显式独立写入多一步，改用续行预写后与旧版同为 15 步。新增真实库审阅链及多守卫证明。把共同出口逐级取补，六友好进展已在 Lean 通过，仍需接所有非空、逐项事实与历史的可达输入、有限重置。当前未找到新增无限候选。下一项由真实图的唯一入边证明友好提交 moves 相容，再合并各时点进展。下次累计检查 15 时 48 分 57 秒。

## 2026-12-26 15 时 48 分 57 秒复盘

在 15 时 50 分接续检查。九处进展、友好提交的移动一致性、忍者替换非空和真实图入口读写关系已通过。此前直接假设公开异规有候选会遗漏两个前驱之间的变化。本次在同一个末项守卫上改查真实取边、写入和递归表达依赖。逐一证明 204 到 227 的使用记录在续行分支实际未改，227 到 205 或 208 的调用名不影响菜单。无需人为补一个可选项。未发现新增无限情形。下一项检查原始域与有效域的包含和预算前提，下次累计检查 16 时 18 分 57 秒。

从 lean 运行 `lake build Rules.FriendlyProgressTail Rules.FriendlyReview`。15 时 51 分验证完成。`Rule.Friendly.Evidence` 中 `reachable_friendly` 覆盖九处，`reachable_extra` 覆盖妹妹内调、忍者替换、公开异规。`consistent_moves` 另供友好提交调用同一跟随引理。用 `lake env lean --stdin` 导入两文件后 `#print axioms` 检查这三项及 `enabled_six`、`enabled_wizard`，均仅见 propext、Classical.choice、Quot.sound。

## 真实可达域和审阅

从 lean 运行 `lake build Rules.FriendlyReviewBudget`。该目标导入以下证明。

* [FriendlyProgressAnyGraph](../../Rules/FriendlyProgressAnyGraph.lean)、[FriendlyProgressAnyPhase](../../Rules/FriendlyProgressAnyPhase.lean)、[FriendlyProgressAny](../../Rules/FriendlyProgressAny.lean) 由真实图的每条入边检查推出任意步尾的 phase 必为五、六或九。普通事件和 AI 共享段内另保留 called=false 的可能，返回友好须排除它。预写决战资格不改变 LL.验锁 读取结果。any_progress 合并锁胜、轮末及各阶段出口。
* [FriendlyReviewInputs](../../Rules/FriendlyReviewInputs.lean)、[FriendlyReviewSample](../../Rules/FriendlyReviewSample.lean)、[FriendlyReviewTotal](../../Rules/FriendlyReviewTotal.lean) 从实际库通过位置、类型和字段许可导出完整读取。actual_six 与 actual_wizard 仅需程序校验、完整状态、归一化和点号。Sample.exact 逐候选以短路守卫和完整历史同条件后缀判定，保留退出和御神木，wizard_both 保留放弃。reachable_review 从真实可达状态的原始进展推出有效菜单存在、非空、按原顺序取子列及菜单与所有有效后继双向对应。
* [FriendlyReviewBudget](../../Rules/FriendlyReviewBudget.lean) 的 Denial.decrease 允许同一目标盘中每个候选读取独立的实质条件和历史，用共同真实槽值及有效候选数量作后两项下降量。revisits_finite 的前提是完整拒绝记录或剩余来源减少，仍须对实际相邻访问分别证明。
* 16 时 13 分前 `#print axioms` 核验 any_progress、actual_six、actual_wizard、reachable_review 仅见 propext、Classical.choice、Quot.sound，Sample.exact 仅见 propext、Quot.sound。15 时 49 分 56 秒生成的 33f7273cd405 通过原有 friendly_policy.py 及四组 Friendly.lean。

## 2026-12-26 16 时 18 分 57 秒复盘

回看逐候选预算与真实流程之间的缺口。三步拒绝后，登记时间必须等于该条边在完整前缀中的下标。16 时 17 分前使用 Stock.nowId，其值还取决于已用来源最大号。用 `lake env lean --run tests/Friendly.lean default` 给合成 WM 快照置 used=[8]、声明后长度 1、真实槽 29。旧构建报“来源号与历史行错位 9，登记行应为 1”。改用历史 loop 列长度，保持原来源号计算独立。16 时 17 分 24 秒后同一输入通过，登记为 1，拒绝到 30 立即排除，原始域仍可重放。这是隔离时间戳的合成反例，未据此断言该快照本身可从合法制作抵达。拒绝本身不增加已使用来源，尚无新增无限情形。继续查真实三条边及相邻成功访问的来源扣减，避免预算定理只验证定义层。下次累计检查 16 时 48 分 57 秒。

## 2026-12-26 16 时 48 分 57 秒复盘

从 lean 运行 `lake build Rules.FriendlyGiftSafe`。补丁后 86cd52c41e13、380666f21e7f 两版 `python -B -u audit/algebra/friendly_policy.py` 合法制作均通过。86cd52c41e13 配套四组 `lake env lean --run tests/Friendly.lean` 的 default、precision、matrix、special 均通过。380666f21e7f 含友好后段及巫师换号前清旧死亡请求。

* [FriendlyReviewColumns](../../Rules/FriendlyReviewColumns.lean)、[FriendlyReviewShift](../../Rules/FriendlyReviewShift.lean)、[FriendlyReviewHistory](../../Rules/FriendlyReviewHistory.lean)、[FriendlyReviewRow](../../Rules/FriendlyReviewRow.lean) 分别证实历史列取值及长度、按行替换、完整日期投影与每次新增记录。 [FriendlyReviewThree](../../Rules/FriendlyReviewThree.lean) 的 Log.registered 把声明、拒绝、步骤尾三条真实边的标记与保留字段接到逐候选的 Registered，仍需从各实际守卫和写入推出这些前提。
* [FriendlyGiftOrigin](../../Rules/FriendlyGiftOrigin.lean)、[FriendlyGiftSafe](../../Rules/FriendlyGiftSafe.lean) 逆查可声明行，再按固定的妹妹键折叠参数分组，免去分析与此键无关的参数生成。Gift.safe_offer 由实际成人属性表及语法树证明妹妹的首个参数必为其他成人。下一步沿一次内调证明无法二次进入，并继续检查真实拒绝与成功扣减。没有新增无限候选。下次累计检查 17 时 18 分 57 秒。
* `#print axioms` 复核 Gift.safe_offer、Log.registered、Denial.decrease、reachable_review 仅见 propext、Classical.choice、Quot.sound。

## 2026-12-26 17 时 18 分 57 秒复盘

从 lean 运行 `lake build Rules.FriendlyGiftSibling Rules.FriendlyGiftBound Rules.FriendlyMeterActual Rules.FriendlyReviewSelected`。直接把能力表带进折叠求值会在表达比较中耗费数十秒。改为先抽象任意子表求证，再把同一组 37 张卡实例化，对应引理约四秒通过。仅停止已确认由本次创建且被后续证明替代的标准输入检查。

* [FriendlyGiftDelegate](../../Rules/FriendlyGiftDelegate.lean)、[FriendlyGiftGraph](../../Rules/FriendlyGiftGraph.lean)、[FriendlyGiftSibling](../../Rules/FriendlyGiftSibling.lean) 由真实内调选择、解释和写入证明 sibling_ne，同一个 Leg 不会第二次进入妹妹内调，未额外添加运行时守卫。
* [FriendlyReviewMarker](../../Rules/FriendlyReviewMarker.lean) 从初值和真实写入推出记录的拒绝行早于当前日志长度。[FriendlyMeter](../../Rules/FriendlyMeter.lean)、[FriendlyMeterActual](../../Rules/FriendlyMeterActual.lean) 从初始安装、预写和提交保持 WM 有槽。[FriendlyGiftBound](../../Rules/FriendlyGiftBound.lean) 由常量表与能力序列证明每个声明来自 37 张卡、下标为 1 或 2，标签唯一确定参数。[FriendlyReviewSelected](../../Rules/FriendlyReviewSelected.lean) 把状态对应的审阅样本与真实菜单等同。
* `#print axioms` 检查 sibling_ne、Log.old、Meter.reachable_meter、Gift.tags 仅见标准三项，Gift.unique_use 仅见 propext、Quot.sound。尚需消除三步拒绝与成功扣减中的条件并对接相邻回访。没有新增无限情形，下次累计检查 17 时 48 分 57 秒。
