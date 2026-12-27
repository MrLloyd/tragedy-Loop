# 九配置从事实到公式，再到实装

[数学条目](../../../docs/math/forward/modules.md)给出规则、实参、顺序和例外。[逐条目录](module-index.tsv)列出 R、I、E 的标题、沿用链、语义分句、事件段数和实际装配点。[冻结来源索引](binding-index.tsv)保留勘误前后分类、原字段坐标及摘要、表达根、引用闭包摘要和性质范围。[见证表](witness-index.tsv)按同一个原键给出测试或定理、所在行和断言范围。见证类型与装配分类独立，合看时按原键连接。

## 核查顺序

1. 从[冻结交接](baseline/README.md)读取命题。逐卡分清制作条件、身份特性、当事人判定、授权席、同批请求、后段和中断条件。沿用时只补被指明的分句，例如吸血鬼只引用杀手第一项。对于公式与来源相异处，先核 [facts 规则入口](../../../facts/AGENTS.md)与所选字段、勘误、FAQ 和项目裁定。
2. [条文对照](link_modules.py)分别登记各规则、身份与事件的语义，包括 130 条直接沿用边。沿用链保留中间层，BTX+.I9 经 BTX.I8 到 FS.I6，持有卡与盘面由当前配置提供。其余分句见 [通用流程](link_flow.py)与[角色和友好](link_friendly.py)。
3. 运行 `algebraSources` 导出正式装配的 297 个公式、257 个节点、发布和有效选择表达。按原值解析引用、作用域、实参语法树、字段和读写路径。位置以表达根和 JSON 子路径共同指定。旧标识、索引及审计数据都不进入席位消息。
4. [双向核对](bindings.py)先比较独立来源集合，再校验原字段坐标的一一性、每个调用点的目标与实参、装配闭包及反查。93 个事件的 121 个段落均用真实当事序取轨并选择正确的第几段。48 个同名共式按标题核对成员集。嵌套只放行 MZ.E11 与 AHR.E7 指定的目标，G10 医院与都市绑定分开验。重复节点按实际键和装配序号区分。
5. [执行证据](witnesses.py)从 [通用](witness_flow.py)、[友好](witness_friendly.py) 和[模组](witness_modules.py)汇总所列断言或定理，校验原键覆盖、入口存在、文件版本和证据索引。证据脚本本身只检查对应与版本。各测试必须另运行，不能从函数名、来源键或索引摘要推出断言通过。

## 差集、实例和运行范围

旧 2477 键包含 364 常量、523 常量字段、1460 计算和 130 引用。勘误前 1735 已登记、742 待核。WM/162.6 的发狂时点勘误后 1736 已登记、741 待核。后者含 666 分支、20 类型与基础运算、19 证明与示例、15 记号与说明、14 可达性与不变量、7 引注。原账全部保留。

最终候选[逐项执行记录](review-9186e1269e.json)保留此次核验的 16 条命令、各自主文件摘要、退出值和实际输出。[绑定范围](binding-scope.json)中，869 项通过[常量坐标](constant-paths.tsv)验证实际取值，另 18 个特性字段需要逐条件展开。组合 1282 项、共式 97 项、独处规则及协议查询 3 项、分句引用 130 项。余 78 项为数学构造或定理说明，没有伪造执行根。来源缺项、额外项、重复原键和未绑定装配入口均为零。正式入口闭包 513 根，协议辅助查询另 8 根，35 个未调用的对照式逐一保留在范围表中，未计为正式分支。

每条冻结分句通过一次原键和字段坐标定位。多个实例可共用同一表达根。只给根及路径时反查返回所有可能经过该根的来源，指定原键后才确定引用实例。闭包包含条件式两侧的静态依赖，某次求值实际经过的分支由测试输入与守卫决定。例如 `MC.E11/效果1` 绑定原始事件数据第 66 行（按零起的实际段列），第 1 段使用 `G8.银色子弹/1`，阶段来源决定在何时消费已登记的轮回结束要求。

[运行分类](witness-scope.json)列出全账、旧 741 项和旧 666 分支的独立统计。标为局部代入的行可同时引用合法历史，表示其中至少一项检查在冻结盘上进行。旧 666 项原分支中，530 项有局部代入、84 项核对合法历史、35 项引用定理，17 项是来源次序、编目数量、仅制作槽或没有独立效果的身份，逐条解释后归为构造。其余行见各自实证或证明。这里的覆盖单位是原始分句或实例。它不等于对每个底层条件子树的每一条路径都从开局跑到，也不能把局部代入解释成任意对局的可达性证明。

## 九配置核验矩阵

L 指 [ReviewScenarios.lean](ReviewScenarios.lean)，M 指 [ReviewModules.lean](ReviewModules.lean)，P 指 [review_scenarios.py](review_scenarios.py)。表中每行另对照制作、发牌、轮末与独立复算的配置输入。R、I、E 分别共 103、110、93 项。

|配置|R / I / E|交叉条件与反例|主要入口|
|---|---|---|---|
|FS|6 / 8 / 7|首队长三选、商议、独处、36 种首答。已揭亲友未死、死过再复活、冒名三种轮初结果|P.setup、P.votes、P.solitary、M.friend、FinaleRound.ordinary|
|BTX|12 / 12 / 9|蝴蝶实际发生、另一人独处、前轮有效友、同日解除与无现象|L.endings、L.firstDay、L.force、L.butterfly、review_event_rows.expected|
|BTX+|13 / 13 / 11|转换、轮初授牌、平民或因果残片双解。删转换读参和删除转换条件分开验|L.opening、L.firstDay、Finale.run、ReviewConversion.check、bindings.converted_sites|
|MZ|12 / 13 / 11|两来源共一次附身、与亲友同批。预言家禁止优先于强迫症，伪造名和真名调用分别核对|L.firstDay、L.follow、L.events、L.passageTest、M.ninja|
|MC|12 / 13 / 11|判密、双胞胎、黑猫、教主六段、猎奇中断及愚者、封锁期限、银色子弹不同阶段|L.passageTest、L.unusual、L.eventEnd、Events.mc、Events.maxStages、review_modules.silver|
|HSA|12 / 13 / 11|地缚与已附着冻结，护卫与提前结束，群众、密尸和死卡。双临时工 729 个元组保留 81 项|M.curse、M.night、L.curse、L.follow、events_q3.main、Friendly.chorus|
|WM|12 / 13 / 11|跨轮首次、日初感应、奖励、真实升降、发狂时点和开关。无面者槽 2 仍不死，深潜者死时升槽并揭示|L.events、L.wmBoundary、L.triggers、L.route、death_wm.check、[WM 复验](wm-review.md)、DeathFlow.wm|
|AHR|12 / 13 / 11|表里与成对答案、移动只加一次、爱丽丝、童谣、提线木偶、魔笛手、奇点|L.moves、L.afterMove、L.singular、M.piper、Finale.ahrTests、review_abilities.chorus|
|LL|12 / 12 / 11|字母双射、代理私信、锁胜及压制、密钥期限、网络名流独立限次、C 整组推理两结尾|L.locks、L.lockAndJoint、L.lockPriority、L.triggers、L.follow、Finale.llTests|

## 首差、修正与依据

- 亲友的公开史原来只保留轮末死亡者。现将本轮已揭和轮末死亡揭示加入局史，复原后再交真实在场亲友。对应 FS.I2、FAQ 410fa8、70858d、7dd606、a65424、fcc109。
- 忍者可报未登场制作身份，尸体照实，临时覆盖不扩充声明域。依据 MZ.I7、FAQ 418b97、894a24、68e791。对 AI 调用自白，B477 只移交事件参数，替名为独立常驻选择，仍由 J 指定。这是两项合成的推导。
- HSA.R3 与 R12 的初区按制作身份及初始版图求域。未登场神灵有初区，远方无版图。依据 B117、139、843 和 FAQ e8b117、9c3b29、24609e，沿用 BTX.R2 的初区解释。
- HSA.E7 的“发生时”要求真实发生。AI 调用即使有六具丧尸也不登记该延迟。对照 HSA.E9，无该限制的群众效果仍在都市执行。见 B475、477，[补充规则](../../../facts/text/references/308fc73ab869b7c4.txt)第 244、610 行和 FAQ 110770、8b3c73。
- LL.R2 改用同区活人实绝、实希修正版图密。G10、轮末及不安定因子的死亡来源取同一值。M.plot 对照同一盘中的影响，含不计尸体。
- MC.E11 按[所选字段](../../../facts/data/incidents/aad4c3acbd89dc8d.json)“该阶段结束时”。[旧资料](../../../facts/text/references/07e7322795e9c687.txt)第 120 行把时点写死在事件阶段。发生在 7，AI 友好调用在 6，当日仍可继续使用其他友好，选择结束才跳轮末。按 G8 Call 组合推导。实测第六阶段调用再使用医生走 108 步，真实发生走 97 步。
- AHR.I13 的可选放置与整个能力不发动分开。无尸或放弃放置时，仍要核全尸密达到三的后段。依据[魔笛手](../../../facts/data/identities/9b0007c5b2f0f01d.json)及 G12.2。
- AHR.I12 另查转附接收者、仙人改选、AI 插入段指定者。AHR.E1 被调用时保留指定卡，完成时过滤仍存活的对象，放弃与未指定对象分开。见 [后段复验](review_abilities.py)及 [Friendly.chorus](../../tests/Friendly.lean)。

## 证明与复跑范围

[事件签发](../../Rules/EventRequests.lean)的 `Rule.Ledger.event_issued` 约束可达、位置合法、实际选择与执行成功的六个七段节点，证明写入的 adds 具有 Certified。它不替代死亡效果或消息内容的条文核对。[死亡与位置](../../Rules/PositionDead.lean)在移动保持及实际提交条件下证明死卡位置和不重复。索引中的 `read_scope` 和 `read_frame` 只说明读取权限与框架。

从 `lean` 执行下列命令。常规复跑不带 `--record`。只有核对新版本后才更新对应的派生记录，冻结账和原始预期保持不变。更多核验见[场景表](review-scenarios.md)。

```powershell
python -B -X utf8 audit/algebra/sources.py
python -B -X utf8 audit/algebra/bindings.py --key MC.E11/效果1 --reverse 式/G8.银色子弹/1/body
python -B -X utf8 audit/algebra/witnesses.py
lake env lean --run audit/algebra/ReviewModules.lean
lake env lean --run audit/algebra/ReviewConversion.lean
lake env lean --run audit/algebra/ReviewScenarios.lean
python -B -X utf8 audit/algebra/review_modules.py
python -B -X utf8 audit/algebra/review_scenarios.py
python -B -X utf8 audit/algebra/review_event_rows.py
python -B -X utf8 audit/algebra/events_prefix.py
python -B -X utf8 audit/algebra/events_q3.py
```

[事件分量核对](review_event_rows.py)逐事件段、逐真实发生或调用入口代入 242 组，比较全部 582 个候选的 19 列。死亡请求按袋比较，同一目标的重复来源保留。对照程序不以实装结果生成预期。绑定负测另行交换医院与都市、改错段实参、删转换条件、删 WM 原键、跳过沿用中间层、重复原键、将有效条目标为说明、逐项删除 Q1 至 Q3、删除 +配、删除实际区域死亡式，均须失败。
