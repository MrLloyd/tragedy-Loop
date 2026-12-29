# 联合求解器发布验收

## 第六步现状

2026-12-29 已启用 [ADR-017 唯一联合入口](../../Protagonist/README.md)。[发布清单](release.json)由 [release.py](release.py) 校验后生成，指定 protagonist.exe。正向版本与[正式复核](../algebra/official-931c8fd1c8.json)一致。前次源码差异和解除过程见[第六步签核](history-verification.md)。

|实查项目|本次结果|
|---|---|
|源码和隔离复建|426 项正向文件一致。工作区、空目录和证明用的联合程序 SHA-256 均为 `7c9b21691b716a263c303edc2a385ec54d1342b4703bc2440444b448fc95be28`。程序、启动器与 39 份验收文件逐项重算相符|
|证明和调用|正向严格验收通过 43 个声明根、50 项公理核验。求解器复编 [66 个声明](proofs.json)，与独立审查版本一致。详见[逐历史证明](../../../docs/inverse/joint-history-search.md)和[前提复核](history-review.md)|
|回归|复验[19 个场景](history-verification.md)、[第五层 17 个场景及第二轮 11 组](rule-verification.md)。[独立差分](history-cases.md)的历史和键均无漏项、多项。九配置 36 种首盘查询重放 56 份候选，八组[开关对照](validation.md)通过。测试台 25 项通过|
|拒绝启动及重开|缺清单、缺程序、程序摘要不符、显式停用均以 1 退出且无标准输出。用第二次请求的完整记录重开，版本回到 1，恢复同一候选和键|
|正式启动器实测|[单席](example.jsonl)三批返回 1、0、1 个键，版本为 1、2、2。第一次和第三次候选相同。[三席](history-example.jsonl)依次打开、临查、自动查询、只记录和续算，版本为 1、null、2、2、2。随后过期与未授权请求均被拒绝，正确版本仍能继续|

本地重验运行 `python -B -X utf8 lean/audit/joint/release.py`。完整命令见[本地复验](history-verification.md#本地复验)。以下保留原验收记录及当时的结论，历史数据不用于本次签发。

## 历次验收

适用 [ADR-017](../../../docs/architecture/decisions/017-joint-protagonist-solving.md) 与 [arc42 第 02、05、09 节](../../../docs/architecture/README.md)。2026-12-28 在 Windows x64 和 Lean 4.19.0 复核。运行方法见[本地协议](../../Protagonist/README.md)。

## 选择分组与结算修订的源码复核

本节按 [ADR-019](../../../docs/architecture/decisions/019-choice-order.md) 单列。下文原验收数字及发布摘要只对应先前版本。本轮没有构建、替换发布程序或启用新的递推优化。

- [正向授权导出](../../Rules/Protocol.lean) 从同一日志前缀生成选择向量。经 [Driver](../../Rules/Driver.lean) 的 observeGrouped 读取。原 observe 仍提供单列。多条回执不得从展平记录猜分组。
- [输入](../../Protagonist/Input.lean) 校验组宽、逐列总和、非零及授权。矩阵按列保存在目标中，零分量保留。追加检查各列，命中与前缀核对均经 [Observation](../../Protagonist/Observation.lean)。group_step 与 fits_of_replay 同时约束消息和分组。见[矩阵双向审查](../../../docs/inverse/joint-review.md)。
- [ChoiceGroups](ChoiceGroups.lean) 取原始制作和标签重放 MZ 破局与 LL 代行者共四条路径。核对逐席消息同观、联合组不同、追加不能重写、MZ 队长单席可辨、LL 单席不可辨，以及拒收缺组、维度或重数错误的输入。[独立协议脚本](choice_order.py) 另含逆序和分段断言，需对应版本的程序才可做进程级核对。
- [StageCases](StageCases.lean) 中 friendly 和 resolutionOrder 验证拒绝重试、未拒即登记、后处理不重复、LL 锁胜、中断、WM 强制揭示与可选升槽分流，以及 AHR 七种选参和子段、⑥⑦权限对照。[MoveOrder](MoveOrder.lean) 用原始标签逐席核对实移与跟随，分两次通过 10 条共 1192 步。MZ 自动与多选各 62 步，HSA 胆小鬼两条各 77 步，MC 双工信件两条各 192 步，次日禁移对照两条各 224 步。检查冻结盘、公示盘、临时位置清空、消息先后与权限。另取孤守两种当事人各走 41 步，确认跟随前只见其他人的落点，随后才见从者结果与回执。未单独重放 AI 内调孤守的多选跟随。
- 本轮按依赖次序将变更源和依赖于变更的源送入仓库 Lean 的标准输入，在内存中检查并直接求值，用已有库读取未变依赖。四条 MZ、LL 路径的组界与命中检查通过。另一次合并当前 45 个源码模块的检查覆盖联合协议、前缀定理、正向驱动、StageCases 中的友好与权限检查，Machine.verify Round.program 返回成功。该方式不产出模块文件或可执行文件，不作为隔离构建、全库定理或正式发布的验收。
- [友好回应](../../Rules/FriendlyDeclaration.lean) 改变限次的写入点，相应更新拒绝时保持次数、接受时登记和返回时下降的证明。到 FriendlyProgressTail 的 52 个模块通过。到 ProgressRevisitReturn 的 216 个模块合并检查在 [ProgressRevisitRecord](../../Rules/ProgressRevisitRecord.lean) 发现两处字符串不等的消去失败，已改为显式不等证明并分别检查两个证明项。修正后未再整链核验。

## 入口迁移时的状态（历史）

主模块已迁至 [Protagonist.Main](../../Protagonist/Main.lean)，[启动器](../../Protagonist/run_protagonist.py)随源码放置，[对照入口](JointBench.lean)归入验收目录。下述封存数据对应迁移前的构建。迁移时正向源码与当时的[发布清单](../algebra/release.json)不符。正向新版通过验收后已重新执行[隔离构建和独立对照](validation.md)、[定理检查](prove.py)和[发布检查](release.py)。

## 核验对象

原始解取[完整定义](../../../docs/inverse/solution-space.md)中同一条合法历史的逐席投影，限[本案范围](../../../docs/inverse/joint-scope.md)，按[游戏键](../../../docs/inverse/script-key.md)取像。正式制作、原始步、状态和消息规则保持原样。[实施前的双向证明](../../../docs/inverse/joint-proof.md)、[交叉审查](../../../docs/inverse/joint-review.md)及[独立反例审查](../../../docs/inverse/joint-review-traces.md)先于优化实现。制作、阶段两组审查者另按实际定义反查调用。以下核验与[独立正向样本](../../../docs/inverse/joint-fixtures.md)相互独立。

[Original](../../Protagonist/Equivalence.lean) 量化一份有限输入、解析值、正式初态与原始可达末状态。同一末状态的记录含整个前缀。由 [visible_observe](../../Protagonist/Observation.lean) 得到每席全长投影。初见取根，由正式制作字段不变性与公开目录确定。规范化等号按逐条完整消息，手牌按实例对、盘面按行、标志按行内重数比较。检查 History、DeathScene 所有盘面行均有独立等号和分号令牌。事件自由标题在消息中不拆行。只检查种类判断范围。对受理的列，首个手牌只能来自点 6，90 或 93 执行后已发越界消息，故 Original 中恰与本案截点一致。原始字符串未用有限字典替代。

## 调用前提

[Theorems.lean](Theorems.lean) 固定 main、原始关系、搜索和两级并集命题的类型。[CastingProof.lean](CastingProof.lean) 接合槽分配、加载及具体编址。[Run.lean](Run.lean) 导入同一生产定义，把证明延伸到真实 Session.run 和版本已发键。共检查 44 个不同声明，逐项传递依赖见 [proofs.json](proofs.json)。只有 propext、Quot.sound、Classical.choice 的子集。无自设公理、占位证明、原生判等替代证明或其他入口。

`Interpretation p` 是对当前正式规则与计划构造的四项**显式前提**。以下是数学推导及调用点审查，未把四项前提本身全部形式化成无条件 Lean 定理。仅对 intake 受理并经 makePlan 创建的 p 应用，不能任意构造空计划套用。

|前提|实参和核对依据|
|---|---|
|encodable|Structural 的生产对象只来自 Make.branch。按各层对象原插入次序写唯一键、数组原序、Unicode 标量和自然数。[逐层编码证明](../../../docs/inverse/joint-casting-acceptance.md#encodable)同时覆盖未通过 F2 的候选。|
|production|由正式首盘反推常驻、神灵、转校生和手下，保留日期、名单、副线及显写来源的原序。F2.槽 同一读集、满配和例外、FS 回传及固定限度的逐层覆盖见[制作调用核验](../../../docs/inverse/joint-casting-acceptance.md#production)。首盘排序及 FS 优先顺序均为互补分桶。|
|privateText|用 [Canonical](../../Protagonist/Canonical.lean) 重建对象，消除异树形反例。依[读集与同标签归纳](../../../docs/inverse/joint-proof.md)及[独立复核](../../../docs/inverse/joint-casting-acceptance.md#privatetext)，只有标题及逐事件秘密说明归空，缺省可选附参与空值同读。逐席发布和游戏键均不变。|
|placed|只对 Start 的实际可达匹配路径使用。四个 point 20 的落点背面、本人紧随的私信和存在时同批翻开分别核对。其余域不需要此证据。[逐项推导](../../../docs/inverse/joint-stage-acceptance.md#实际入口与放置前提)覆盖中途停止、追加和原始同序配对。|

逐个检查[槽容量和回传](../../../docs/inverse/joint-casting-acceptance.md)。mask_iff 与 remaining_iff 保证任意宽度的副本位对应原边。容量为库存重数。没有经 strictCut 核实的失败不删边。propagate_iff 以各关系有证人为前提。FS 前移只在规则、人物白名单及无友好声明条件下进入，且删边仅用在 R3 配 R6 的主谋。此处⑤没有减版图密的来源，故数值变更行必为增长，轮重置不在⑤。其他来源或未决项仍保留。遇到新模组或规则改动应重新核前提。

[阶段复核](../../../docs/inverse/joint-stage-acceptance.md)覆盖 306 项。索引反查和侦探位置下仙人正负区间只影响尝试顺序。核对 contains_iff、interval_support、choicesWith_exact，任意排序均保留两桶。正式 301 后逐席前缀才决定是否进入效果，真实名、未发生、实际通过者及当前限度不被提示替换。实际候选从有限层取具体 X，重复使用同一制作。共享只用整状态、同目标及余深相等或相同父问题下的重复标签。cachedPage_eq 对任意存在的缓存内容成立。作用范围是一项最近结果，未作跨状态近似合并。

## 从执行结果反推与覆盖

1. [main](../../Protagonist/Main.lean) 仅进入 [serve](../../Protagonist/Protocol.lean)。request 经 handle 及 [intake](../../Protagonist/Input.lean) 检查字段、席别和版本。初见不一致及 LL 字母矛盾走独立全域反证，见[范围证明](../../../docs/inverse/joint-proof.md)。不在普通调度上推断全域无解。三席初见逐份保存在 headers 中，禁止通过追加修改后两席初见。进程授权是调用方的责任。
2. [Session.start、one、run](../../Protagonist/Schedule.lean) 的普通初态为初始层、turn=0、地址 (0,0)、无已发键。page_total 用正式 Installed.initial 及原始可达性保证逐页求值。search_sound 无放置前提即可从命中恢复原始标签列。every_page、visit 给出逐项可靠性，search_iff、page_complete、fair 和 union_iff 对任意目标、有限深度及游戏键构成反向覆盖。遍历不限层数，未限制静默长度。
3. 追加合法性由 extendsOld 检查。上次已发键的状态由 page_anchored 或 extend_sound 给出锚点。transfer 只用席序及初见不变。resume 每次消耗一个旧锚点并返回可达新命中或空值，游标不前移。有限队列耗尽后即满足 Clocked p 0，旧队列产生的本版已发键也已可靠。旧失败不会传给新版本。
4. run_one 展开真实的一次工作。advance 证明时钟、页号及已发键的变化。ticks_sound 逐步证明已发键均有原始解。ticks_exist 与 run_union_iff 证明从上述 Clocked 起点持续运行，其已发键集的并等于 Original。具体为每个地址由 fair 找到 i，奇数步 2i+1 检查该格，同键若已发仍在 keys。内核证明的是单位调用及累计键。任意正额度和 JSON 输出另由以下循环核对。每次循环只调用一次 one，并恰在 credit 新增键时把同一个候选与键压入 results。初始结果数组为空，按循环次数归纳，任意分批的状态就是同数单位调用的状态，结果为依次新增的键及候选。正额度连续调用的累计次数无上界。commit 只有整体成功才写回。未声称 Lean 已形式化操作系统、内存可用性或外层 I/O。

[续算测试](Continuation.lean) 使用正式第二日第 90 与 92 边的两列目标。旧命中的后续无解，版本 2 第一次为空，再从根找到同制作的另一路径。另限定两个真实分配验证此前未扫描项，追加与从头均为两键。还检查连续静默段、短深度后重开、256 个地址及 100003 的限度层。大数项是地址测试，没有将未重放的值当成解。拒绝重试本身可能重复发布消息，未把它误作无消息边。

## 复验与发布

在仓库根目录执行。以下命令不更新封存。制作小图、正式阶段以及完整隔离环境的复算命令分别见[制作](../../../docs/inverse/joint-casting-acceptance.md)、[阶段](../../../docs/inverse/joint-stage-acceptance.md)、[隔离与四项对照](validation.md)。

```powershell
python -B -X utf8 lean/audit/joint/prove.py
$env:Path = (Resolve-Path .tools/lean-4.19.0-windows/bin).Path + ";" + $env:Path
Push-Location lean
try {
  lake -f protagonist.toml build continuationCases
  .\.lake\build\bin\continuationCases.exe
  python -B -X utf8 audit/algebra/verify.py --strict
} finally { Pop-Location }
python -B -X utf8 lean/audit/joint/release.py
```

[隔离记录](clean.json)只含新程序与正式基础库。实际构建 99 模块，工作区和空目录程序同摘要。核对正向封存 426 项。正式正向程序与[发布基线](../algebra/release.md)相符。运行依赖方向为协议、联合求解器、正式规则和通用求值器。求解数学层不改正向定义。权限来自输入列，程序不接触事实快照、测试预期、真实主持端记录、UI 或决策器。未接入分席服务。

[清单核验](release.py)读取隔离、定理、对照及运行检查记录。临时目录仅放入启动器、清单和已核验程序，测试缺清单、缺程序、异版和停用标记均阻断。仅凭单席历史另起进程，版本重回 1，结果与追加一致。[发布清单](release.json)只指定 protagonist.exe。启动器检查启用标记及实际程序摘要，检查失败或进程异常即停止，不尝试历史实现。需停用时将清单的“启用”设为 false。正向规则、入口或前提有变化时先停用，定位首个变化文件，复核证明与回归后才可更新封存。
