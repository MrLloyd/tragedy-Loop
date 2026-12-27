# 解空间基线验收记录

2026-12-27，本机 Windows x64，Lean 4.19.0。命令见[复验](README.md)。本次 solver.exe 的 SHA-256 为 `75B8135381DB8FFCBFF98BE3B593CC4AD23E9B65551E97A456D19CC82D527A0D`。摘要用于定位此次运行。

## Lean 全称结论

- [Code](Code.lean) 的 decode_encode 证明每个有限串都有原像。
- [Layers](Layers.lean) 的 child_iff 用正式 edge_iff 将原始标签的枚举与 step 联系，layers_iff 证明任意层存在与归纳可达等价。
- [Observation](Observation.lean) 的 author_excluded 排除 J。history_congr 在初见与本席消息相等时保证观察相等，silent_record 要求该边投影为空且初见不变。
- [Solve](Solve.lean) 的 Solution 直接使用 Casting.Valid、start、Reach 和 observeHistory。scan_iff 检查单格内的证人，all_cells 通过 Casting.legal_iff 和串满射连接原定义，exact_solution 与 output_exact 证明对角线覆盖。solve_exact 对任意起始文本列表、视角、观察编码及剧本键证明所有阶段输出的并集等于原定义。persists 证明同一查询扩大阶段不丢键，unique_keys 证明去重。单一阶段没有完备性主张。
- [Check](Check.lean) 已核验主命题及传递公理。solve_exact 与 layers_iff 用 propext、Classical.choice、Quot.sound。decode_encode 与 unique_keys 只用 propext。其余列印项用 propext、Quot.sound。未引入证明占位或新公理。

上述定理以正式协议和正向执行定义为边界。F1 判同键的双向解释、各消息内部排序的规则含义、每份规则配置能写成 JSON，分别见[数学文档](../../docs/inverse/solution-space.md)及其链接，采用书面论证。未在 Lean 内证明 JSON 库、机器资源、编译器、标准输入输出、Python 调用层及全部正向规则与原始资料之间的对应。输出证明针对成功键的集合。命令行遇到初始化或观察错误拒绝整个片段，不能当成该片段已算完。

## 有限实测

- 两套 Lake 构建成功。正向严格校验通过 43 个声明根及 47 项公理核验。原有正向验收没有覆盖新增求解器。项目根目录 17 项单元测试通过。
- [回归](regression.py) 覆盖九配置初见，名单日历倒序、不同标题和非法轮数，唯一槽来源的省写与写出，仙人限度 10⁸⁰ 和 10⁸⁰+1，随机访问已编码格和累计阶段，重复起点、空片段与拒绝 J 读取。
- FS 两条正向前缀分别答平民与主谋，末状态字段完全一致且末三条消息一致，较早作答不同。LL 两次抽取对 0 席相同，其他席可分。单席各有证人的两份 A 在联合查询第三层无法同时成立。由抽取双射及首轮抽取时点可独立排除该历史。重复盘面消息和提前一层均不匹配，首队长选完即可匹配未结束前缀。
- [批量测试](inverse_batch_test.py) 五项通过，含真实程序联测。九次提交得到六个不同键。上述结果不代表全域穷举。

## 首轮盘面增量递归验收

2026-12-27，Lean 4.19.0，增量版 solver.exe 的 SHA-256 为 `97B6CAE72C53C19ED0597F7EE56ACC3A296E0FD833BCA4F8AC1112A648DE4748`。历史基线的摘要只定位原次运行。[数学证明](../../docs/inverse/incremental.md)保留原 Solution。复验命令见 [README](README.md)。

|数学义务|实际声明与边界|
|---|---|
|根与分割|[Incremental.lean](Incremental.lean) 的 root_iff 对应原 cell。layer_first、split 拆分原始第一步，visit_preserves、resume_preserves 证明任意目标、将来观察、追加预算和键的覆盖等价。|
|命中暂停|visit_reads、resume_reads 用整棵子树同键和零步证人证明可直接读出当前键集合。无需假设消息前缀可在每条路径上截出。|
|跨请求|Cache 携带 Exact 字段，initial、bump、settle 分别证明初始、增量引入下标与续查保持覆盖。stage_cover、query_stage、atStage_iff 对每个不回退的绝对阶段给出双向等价，query_exact、atStage_exact 经 solve_exact 得到原始 Solution。|
|入口|[SolverMain](../SolverMain.lean) 的 request 先用原 normalizeHistory 和受众检查。begin 使用 initial，advance 只用上次成功的 cache，不接受更换起始表。[Session](Session.lean) 的 create_iff、advance_iff 证明返回的受众、起始表、规范历史、阶段与键集。reply 检查错误并使用原 keys 和代表查找，成功才替换会话。|

接入前独立推导与反例审查核对了原子多消息、同键多路、未访问格、静默、首盘与初见差异、错误时机和入口前提。[Check](Check.lean) 检查的新增阶段与会话定理只用 propext、Quot.sound，无界等价另用 Classical.choice。没有增加公理或占位。Lean 证明针对成功键的存在性，不宣称覆盖次数、代表写法、序列化、错误时点或运行资源等价。CLI 检查消息前缀仅约束协议，键集证明对任意规范历史成立。

[增量差分](incremental_test.py) 五组通过。FS 四组合在首盘同时保留，首轮即出现的神灵另有对应首盘，越界轮日被拒。第 10 步出现转校生筛至两种，静默时仍为四种，到阶段 2 未见她才筛至另两种。其余覆盖同阶段续算、手下四条秘密路径、原子批截断与补全、预算不足、规范顺序、LL 联合冲突、重开及错误回滚。与同阶段原始 solve 比对键集。旧九配置回归、批量五项、根目录 25 项测试和正向严格核验（43 个声明根、47 项公理）通过。正向严格核验范围仍不含求解器。

分层复核按架构第 05 节完成。新增语义在求解器数学层，执行只依赖既有正式规则、观察和求解基线。协议不代算规则。未改事实、正向引擎、共享观察语义、决策器、测试 UI 或运行适配。

## 公开首盘直接构造

2026-12-27，Windows x64，Lean 4.19.0，solver.exe SHA-256 为 `A3367B43E6B3B18C4015E691A88920D817CF936A9F74251F304E53CCF199F5DA`。命令见 [使用与复验](README.md)。先交叉审查[结构分解](../../docs/inverse/construction.md)和[首盘规则引理](../../docs/inverse/opening-rules.md)，再实现和核对执行入口。

|范围|验证结果|
|---|---|
|规则和表示|标题和逐日秘密说明的无关性是用户裁定。游戏投影保留其他字段，仙人限度在首盘表示为 X∈ℕ。[OpeningQuery](OpeningQuery.lean) 的 title_ignored、day_iff、limit_forms 分别核对两个文字位置及限度的适用性。|
|生成覆盖|[CastingPlan](CastingPlan.lean) 读取正式槽表达，用带来源多重集排列；[Opening](Opening.lean) 取首轮位置、各日选项、附参和分块下标。[逐项证明](../../docs/inverse/construction.md)覆盖反排号、日历与全部制作域。该覆盖是书面证明和独立代码审查，未在 Lean 内形式化整个生成器的满射性。|
|默认页|[OpeningProof](OpeningProof.lean) 的 verify_sound 证明输出有原始证人。page_iff、Opening.default_page 对任意给定页与路径证明无错时成功键存在的充要条件。默认页不依赖任何原始文本遍历。|
|合并核验|combined_exact 对任意直接页序列证明叠加全部原始对角线后的并集等于原 Solution。projected_exact 对任意行投影保留同配置证人。Opening.query_exact 把成功解析和分页下的所有可选轮次并集与原始解的族投影双向联系。这一结论不能替代生成覆盖证明。|
|命令行|[SolverMain](../SolverMain.lean) 的 openingReply 在规范化成功后直接调用 Opening.query，未给 round 走 direct，显式轮次走 checked。原 reply 检查所有错误、取 keys 和对应代表，之后 Opening.template 输出无私有文字的模板。任意页可能仍有候选被正式制作或整段观察拒绝。|

[Check](Check.lean) 复核新增定理。title_ignored 无传递公理，day_iff 使用 propext，limit_forms、verify_sound、page_iff、default_page 使用 propext 与 Quot.sound。combined_exact、projected_exact、query_exact 另使用 Classical.choice。无新增公理和占位。作用域限正式语义，不包括 JSON 库、编译、I/O、资源和协议传输的机证。

- [全页复验](opening_fs_audit.py) 以 6 个进程核对 443 页，每页 100 项。独立用不重复取卡枚举全部规则、角色身份、暴徒数和自杀当事人，逐项消去匹配项，最终无剩余，得到 44300 个不同族键。该实例全部通过，不能把一般页的 total 当作合法解数。
- [首盘联测](opening_test.py) 9 组通过。九配置均从正式首盘定位原样例并还原为原键。另测神灵、转校生、手下、领地差分、LL 联合冲突与授牌、MZ 同名真实事件、初见越权及非首盘拒绝、超大轮日、空日历、仙人 0 与 10⁸⁰、文字列与公开说明。
- 两套构建、旧九配置回归、增量 5 组、批量 5 项、根目录 25 项测试通过，正向独立严格核验通过 43 个声明根和 47 项公理。原程序历史基线摘要不用于定位新版本。
- 架构第 05 节复核通过。新增运算只在求解器中，依赖正式制作、正向重放与授权观察；无 UI、决策器、适配层、事实库或正向引擎改动。旧输入格式、具体剧本键及增量会话保持兼容。首盘模板没有自动代入后续仙人变量。

## 共享校验与默认分页

2026-12-27，Lean 4.19.0，Windows x64。当前 solver.exe 的 SHA-256 为 `F06FC75B904A1CB06B452F420E18ABFE2A8A63721DE572DDFACC966B229031F0`。对应 [ADR-013](../../docs/architecture/decisions/013-shared-opening-checks.md) 和[书面证明](../../docs/inverse/shared-checks.md)。以上旧版记录只描述当时版本。

| 核查目标 | 实际结论 |
|---|---|
| 副线 | [SwapAudit](SwapAudit.lean)归纳核查表达式读集。仅允许成员读取，另对 F2.选择 的实际求值逐对核对。[Swap](Swap.lean) 的 parse_eq 对任意缓存和 JSON 成立。哈希碰撞不会绕过检查。[CastingPlan](CastingPlan.lean) 的 plans_eq 证明复用自带和槽表后整张计划表逐项相等，包括失败。 |
| 观察 | [ViewCache](ViewCache.lean) 的 check_eq 对所有可构造缓存和所有状态成立。保留最近四种输入，包含有序的授权消息。仅在本次查询内共用匹配结果，仍逐制作重放。 |
| 执行 | [SharedChecks](SharedChecks.lean) 的 initRow_eq、paths_eq、one_eq、scanPage_eq 保留首次命中及错误。[OpeningRun](OpeningRun.lean) 的 runQuery_eq 证明 SolverMain 调用的函数与原逐项核验 query 在任意参数下返回同一个结果。 |
| 构造 | [OpeningDomain](OpeningDomain.lean)、[PlanCoverage](PlanCoverage.lean)、[Unrank](Unrank.lean)、[分配](Distribution.lean)与[分页](Paging.lean)分别核对名单、时点、路径选项、计划、槽排列、复制覆盖和混合进制。all_pages 从成功解析和读取块推出任意正页长均能生成，含越过末页的空页。 |
| 直接全页 | [OpeningCoverage](OpeningCoverage.lean) 的 emitted_sound 不需要假设。run_structural_iff 针对无错遍历和无下标结构定义，run_rules_iff 另需计划目录无重名。run_exact_of_normalize 明列 NormalizeWitness。三者都固定为默认入口，未叠加原对角线。 |
| 规则层边界 | [Cutoff](Cutoff.lean) 证明任意静默尾段可截，首次复原长 4 至 6 步。后续对 HandSource、初见、分配、候选页及重放的核验见下节。 |

### 复验结果

- 两个正式构建与 `lake -f solver.toml build Inverse.Check` 成功。[Check.lean](Check.lean) 输出 78 项传递公理检查，只有 propext、Quot.sound、Classical.choice。未新增证明占位、原生判定公理或用户公理。
- [SharedTest](SharedTest.lean) 检查了八个非 FS 模组的两种副线顺序、非法轮数诊断及缓存命中。LL 单轮同摆位且希望不同的两种制作混在一页，另含反序、重复及无法解析项。单席和授权三席均与逐项核验一致。
- [FS 独立全页比对](opening_fs_audit.py) 以六个进程复验 443 页、44,300 个不同族键，无遗漏或重复。另通过首盘 9 项、增量 5 项、批量 5 项、九模组回归、根目录 25 项和正向严格核验。正向严格核验覆盖 43 个声明根与 47 项公理检查，独立于求解器。
- 同机抽查完整回包。按 [opening_test.py](opening_test.py) 的初始 FS 配置依次查区间 [0,100)、[715,745)、[0,100)，再以 LL 样例 ABC 正常复原查 [340213,340223)。前后每次回包序列化并按对象键排序后的摘要分别一致。第二次 FS 首页实测从 2.381 秒降到 1.454 秒，LL 该页从 0.375 秒降到 0.198 秒。单次墙钟读数仅供定位开销。
- 分层复核保持了事实库、正向模型、决策器和 UI 的边界。未使用隐藏配置作为 opening 的输入。正式调用仅向逐席授权历史求解，公开模板不作为增量会话的具体制作。

## 原始证人归一化的分项验收

保留原 `NormalizeWitness` 和默认入口。以下是后续验证，与前述 78 项检查的构建分开记录。数学范围见[从任意原始路径到候选页](../../docs/inverse/shared-checks.md#从任意原始路径到候选页)。

| 项目 | 本次核验 |
| --- | --- |
| 首盘截断 | [Hand.source](HandSource.lean) 从真实程序和逐席手牌条件推出 HandSource。[Wire.ends](HistoryWire.lean) 在首盘解析成功和消息列回读保真时推出逐席条件。`normalize_first_iff` 把原始命题限制到首次复原，`projected_launch_iff` 把路径范围限制到 210 项，仍量化任意原始配置。 |
| 制作与候选 | [初见字段](OpeningModule.lean) 在模组、日历文本回读保真时给出 b.m 和排好序的公开日历。[assignment](Normalize.lean) 从原制作、同一计划及名单排列恢复分配，覆盖 LL.R9 和 BTX+。`candidate_on_page` 在给定该名单、坐标范围及目录读取成功时，给出真实候选页中的位置。 |
| 判同与重放 | [scriptKey_perm](Identity.lean) 保持名单和日历重排下的键，`calendar_permutation` 连接事件秘密说明投影。[substitute_replay](FirstWitness.lean) 处理标题和仙人限度，按同一标签重放至首次复原。只改这两个字段且满足原路径在筛选表、配置文本读回等条件时，`FirstWitness.by_rules_of_ordered` 推出 ByRules。 |
| 未闭合 | 首盘差分与名单、初区、原登场及领地参数的对应，实际标签与观察筛选的对应，重排、补写来源和清空秘密说明后的制作及重放，以及三项文本保真条件。未将 `NormalizeWitness` 改写为已证。 |

在 lean/ 下执行 `lake -f solver.toml build solver Inverse.Check` 和 `lake -f solver.toml env lean Inverse/Check.lean`。125 项传递公理检查全部通过，只见 propext、Classical.choice、Quot.sound。求解器二进制 SHA-256 为 `C5942E2CBE3759DEC6F07575D96FAD53D594F75894600C29A3B90220ABE59A24`。本次重跑 `python -B -X utf8 Inverse/opening_test.py` 通过 9 项，`python -B -X utf8 Inverse/incremental_test.py` 通过 5 项。
