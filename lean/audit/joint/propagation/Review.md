# 第五层独立复核　调度、真实时间读点与隔离注入

审查对象为当前工作树中的唯一联合求解程序。旧发布门槛、旧记录、事实库和正向规则未在本次复核中改动。依据[原始解空间](../../../../docs/inverse/solution-space.md)、[编码前核签](../../../../docs/inverse/propagation-signoff.md)、[作用域](../../../../docs/architecture/decisions/020-joint-propagation-scope.md)与[架构 02、05](../../../../docs/architecture/README.md)区分全称结论、真实有限路径和仍待核签的前提。

## 复算方式

从仓库根在 PowerShell 运行。默认在标准输出给出结论。本次各验收脚本接受 `--out 新文件路径`，拒绝覆盖已有记录。复算临时轨迹后，可用 ReviewIndex 的 `--evidence 路径` 读取该次新轨迹。

```powershell
$env:Path = (Resolve-Path .tools/lean-4.19.0-windows/bin).Path + ';' + $env:Path
Set-Location lean
lake -f protagonist.toml build protagonist Protagonist.ScheduleProtocol Protagonist.FrontierTrace Protagonist.Projection
lake -f protagonist.toml env lean audit/joint/propagation/ScheduleTheorems.lean
lake -f protagonist.toml env lean audit/joint/frontier/Entry.lean
lake -f protagonist.toml env python -B -X utf8 audit/joint/rule_index.py
lake -f protagonist.toml env lean --run audit/joint/propagation/ReviewRaw.lean
python -B -X utf8 audit/joint/propagation/ReviewFault.py
python -B -X utf8 audit/joint/propagation/ScheduleTrace.py
python -B -X utf8 audit/joint/propagation/ReviewEdges.py
python -B -X utf8 audit/joint/propagation/ReviewIndex.py
python -B -X utf8 audit/joint/propagation/IntervalCases.py
python -B -X utf8 audit/joint/propagation/ChoiceIntervalCases.py
python -B -X utf8 audit/joint/propagation/ChainIntervalCases.py
python -B -X utf8 audit/joint/propagation/HospitalCases.py
@'
import sys, tempfile
sys.path.insert(0, "audit/joint/propagation")
import ReviewFault as audit
with tempfile.TemporaryDirectory(dir=audit.HERE) as staging:
    binary = audit.link(audit.Path(staging), "ReviewAccess", False)
    audit.sp.run([binary], cwd=audit.ROOT, check=True)
'@ | python -B -X utf8 -
```

所有临时链接从实际 `protagonist.exe.rsp` 提取对象，只在临时目录替换验收程序的入口及被测变体。先后核对程序、链接响应及对象摘要。构建过程中发生漂移的预演没有记作通过。[七项注入及原始轨迹](ReviewFault.json)、[逐批计数](ScheduleTrace-final.json)、[逐式](ReviewEdges-final.json)、[清单](ReviewIndex.json)记录连续段消元接入前的 `dd641d04e7344a8d7836c1cc0b7933817559e5fa1cc888ec7d181f4ced10d1ed`。补签后的实测单列，前后按不同摘要判别。

## 同版来源到逐式轨迹的独立反查

验证时须比对记录中的入口及对象摘要。复算时先运行 [rule_index.py](../rule_index.py)，从现行 AlgebraSources 解释导出并核对绑定，再用 [ReviewEdges](ReviewEdges.py) 的临时对象独立对照，最后用 [ReviewIndex](ReviewIndex.py) 从原件和正向表重建反查。生成新证据时应使用工作树副本，不能覆盖历史输出。审查目标中的每份原件和轨迹键都可在[清单](ReviewIndex.json)反查。

1. `sources` 按原件 ID 反查 [catalog](../../../../facts/data/catalog.json) 的 scope、种类、名称、出处、逐条文件摘要、旧条款摘要、旧证明行和本次证明行。原件及旧表各 849 个，103 规则、110 身份、93 事件、43 角色、21 牌、479 问答。790 适用，32 部分，27 域外。新表可定位 843 个键，缺的六个全为民间角色，另 21 个域外问答在新表中明示域外。D、Q1–3、+配、+答等项目裁定另在正向原键内，不能从题号外推同名规则。角色的 46 个能力号按本人和后缀单独比对。以上各范围的静态差集为零。
2. `addresses` 逐一定位 [binding-index](../../algebra/binding-index.tsv) 和 [witness-index](../../algebra/witness-index.tsv) 的行号，二者 2477 键相同。取原始域闭包，含初始三式、F2.Valid、F4 五式、发布、除 90–93 外的原节点，递归展开 [graph](../../algebra/expression-graph.json) 中的有序引用，得 487 根。全部 556 根、2108 个引用，摘要 `61d20fec59c0274c0de59281cf1ac9823a56f00a86035bf660e1002fa94c74e8` 与本次重导一致。三项保留总数的删改都在正向核对中检出。
3. [表达实测](ReviewEdges-final.json)从原 [ReviewPath](ReviewPath.lean) 临时增加原节点序号、标签模式、原参数列和实改字段。只在临时副本包围 [Machine.step](../../../Calculus/Machine.lean)、[EffectSupport.keep](../../../Protagonist/EffectSupport.lean)，从 [eval](../../../Calculus/Eval.lean) 的实际调用记录每次 `readAt` 的带视图字段及 `locate` 前的完整参数值。所有原有计数和权限检查必须与无插桩运行相等。脚本使用 Lean 4.19.0 的实际 C 生成形式。正式链接中没有这些探针。Windows 工具链缺少 stdio 头时，探针对 fopen 和 fprintf 的外部声明会给出编译提示。
4. `edges` 的每行依次为一步起算的原步数、零起节点序号、模式、参数、实际改变的字段名、被旧目标排除的权限数、完整步读列、提前式读列。两读列是对 `index` 的零起引用，逐次保留重数。字符串 0/、1/、2/ 依次代表 now、frozen、past，数组为式名与真实 V 值。按边核对四权限及旧目标每次读序相同，只保留一份。662 边合计正式步 235309 项，提前式 135919 项，每条提前式读序均为相应正式步读序的保重子序列。这一关系本身不证明逐值反向推论的强度。
5. `roots` 逐根列出样本出现的位置。同一边同一带参数调用的重复进入在这里去重，原始重数见两读列。九条真实路径直接定位 68 个节点，106 个式在提前读列出现，另 9 个式仅在完整步中触发。上界另 304 根未取得本探针的独立节点或式名命中，含直接内联求值的发布和未在步探针内测量的制作。域外、辅助与未调用合计 69 根。字段变化 900 项的下一次同名触读见 `changes`，587 项在下一写前或同批再次触读，218 项先遇同名写入，95 项截至本次样本末未再遇读写。这里未区分同名读取究竟取哪一个历次行、覆盖批中的读写先后或有无区分力，不能声称纯更新已全部追到有效使用处。
6. 原键按与其绑定的直接根相交情况分组。869 静态值和 78 构造或定理不按名称命中。12 个只指向域外或辅助项。另有 1128 个与效果式调用相交、156 个仅达到同一节点或同时有正式调用、92 个仅有正式式调用、142 个没有相交。每个组的成员、定位行号和首个可比样例在 `addresses`。模组键限定到该模组，不能据同一模组推定同一条款。例如 FS 第 39 步真实日历是 FS.E5，自杀。FS.E2 两条效果绑定的 F1.事件也被这一步调用。这一交集完全不能证明 FS.E2 医院事故的触发、两条必要后果或保护例外，本表故意同时保留两键，防止把共享读点误记作覆盖。问答只按原题和适用分句接入证明，未凭共式名认领额外运行证据。

### 按来源拆分证据

以下取[补签后逐键记录](ReviewIndex-interval.json)按键前缀汇总。静态和构造列只有来源、位置或正向定理层面的证据。效果、节点、正式三列按这个先后次序归入第一个相交类别，故每行每键仅算一次。直接式及实参必须另查 [ReviewEdges-interval](ReviewEdges-interval.json) 的逐步记录。未交集列在本组探针中没有直接动态证据。即使某类未交集为零，也没有断言该类每个逻辑分支均触发。

|前缀|静态|构造|域外或辅助|效果式|节点|正式式|未交集|
|---|---:|---:|---:|---:|---:|---:|---:|
|K|222|0|0|23|3|36|2|
|FS|39|0|0|38|2|0|4|
|BTX|64|0|0|64|5|0|3|
|BTX+|70|0|0|74|4|0|7|
|MZ|69|0|0|80|7|1|4|
|MC|69|0|0|70|2|0|0|
|HSA|66|0|0|76|8|1|10|
|WM|71|0|0|77|4|0|3|
|AHR|69|0|0|103|12|1|12|
|LL|69|0|1|103|5|3|19|
|J|31|0|0|12|0|0|0|
|H|30|0|0|11|0|0|0|
|项目裁定|0|0|2|3|0|1|0|
|F2|0|0|0|23|0|0|35|
|F9|0|0|0|0|9|0|5|
|F3|0|5|0|20|6|0|3|
|F4|0|8|0|18|4|0|1|
|F7|0|19|0|6|0|0|1|
|F8|0|23|0|0|0|0|2|
|G1|0|5|0|12|0|0|1|
|G2|0|0|0|35|0|1|1|
|G3|0|0|0|37|2|0|0|
|G4|0|8|0|26|8|0|2|
|G10|0|0|0|5|6|0|4|
|G12|0|5|0|31|7|1|2|
|G5|0|0|0|11|7|0|3|
|G6|0|0|0|59|0|0|1|
|G7|0|1|0|6|10|10|7|
|G8|0|0|0|29|18|1|4|
|G9|0|0|9|16|13|0|0|
|G11|0|0|0|16|7|0|0|
|K1|0|0|0|7|0|3|0|
|K2|0|0|0|17|2|9|0|
|K3|0|0|0|0|0|15|0|
|K4|0|4|0|4|1|7|4|
|K5|0|0|0|4|0|0|0|
|记法与共同证明|0|0|0|12|4|2|2|

### 确定段的反例及实测

[实录反例](../../../../docs/inverse/joint-interval-cross.md)已由原正向入口独立复演。在 [IntervalCases](IntervalCases.lean) 中从相同 FS 开局前进 32 步，按三单席和明示联合分别从真实步生成授权目标。程序先核五个原始标签和次步自动提交，再分别对旧短目标、结束目标、四个实增目标求解。实际域按原标签和原序比较，状态按含日志的全态比较。直接测从共同父建立的一波完整前沿，不将这个局部前沿冒充从对角枚举重跑的开局。

旧版 dd641d04 在四权限均失败。原 1–4 号真静默支仍全保留，但阶段 6 目标仍带 0–4，四个实增目标也全带 1–4。补签后入口 `38e0dc56fdea300349ace636300326b92c9f7a473d08c008c927c79b0c0ee18e` 的[实测](IntervalCases.json)中，四权限的旧短目标均保留 1–4，阶段 6 目标只留 0，四个实增目标依次只留 1、2、3、4。原前沿有共同父和四子共五态。旧短目标追加阶段 6 后，保留全部原状态并恢复 0 号，共六态。以阶段 6 从共同父重开只需父与 0 号，共两态。追加任一实增目标时只在五态外增相应提交后继。从共同父重开两波各留父、对应静默子及其提交后继。两种路径的命中与未达状态数量要分别检查。

[单独注入](IntervalCases.py)对临时 C 副本中的实际 remaining 作动态作用域标记。在其内部触及 Machine.step、execute、record、normalize 的受测符号即中止。无干预时通过，且与无插桩对象同答。只将 Interval.keep 的结果改为放行后，旧域重现，三单席及联合均检出，阶段 6 重开退回六态。这项干预保留 EffectSupport。另有双守卫停用负测，专查回放才发现冲突的退化。此处不能由“未触及四个符号”反推没有内联等价实现，另查 [Interval](../../../Protagonist/Interval.lean) 的 Cut、changes、link、demand、back 及[投影定理](../../../Protagonist/IntervalProof.lean)。程序按候选父的原字段及已有 after 求值，没有另造完整日志或重入执行缓存，调用的 eval、install、transfer 和 bindOffer 是正式算子。当前段的零界和多值后继均给保留，无法据本例证明整层开放解释都已获得完整支持。

### 前后两版逐项核实

- [逐式读值](ReviewEdges-interval.json)与[清单](ReviewIndex-interval.json)对照 dd641d04，除了入口、链接清单及轨迹摘要，所有参数、读列、交集、后续触读及来源行号均相同。两次比较对象都是同一版正向表达和本步 EffectSupport。后段的选择性另由上面的五行测试检查。
- [七项隔离注入](ReviewFault-interval.json)按 38e0dc56 重新链接。停用提前效果的负测同时关闭两道筛选。第一次试验的临时 C 包装误释放借用参数，触发 Lean 运行库断言，该次未记通过。对照编译器的 boxed 桥更正所有权后从头重跑，七个干预均检出，其余字段与旧组全同。
- [调度与四项同答污染](ScheduleTrace-interval.json)的 36 份输入共 216 个请求。逐行比较两版本的 reply 摘要，差异为零。只在 HSA 的三单席和联合观察各有五行内部状态变化。首次 append 各自的正规化 5 降至 1，实际执行 4 降至 0，首次访问旧前缀 2 降至 1，各自旧版维护的 9 态从这次起变为 5 态。其余 32 组连同批次内计数不变。去掉开局后，36 组的正规化总计从 148 降至 132，实际边从 144 降至 128，首访旧前缀从 72 降至 68。两版本都读取已有初始化树 124 次，切点检查 412 次，命中 172 次，重复初态、解析、正规化、执行及游标重置均为零。这里的节省只衡量正式请求次数，确定段内也有表达求值，不能从这些数字断言总耗时减少。

## 从原始步复算

[ReviewPath](ReviewPath.lean)依次对[九份既有配置](../../../tests/configs.json)运行 `Flow.beginGame`、`Machine.normalize` 和原始域第一行的 `Machine.step`。每个时点按 0、1、2、joint 分别调用 `Protocol.groupedView` 及 `intake`。未向传播函数提供幕后真值。审查端单独保留真值，用其检查一份半成品赋值是否会被拒绝。真实执行、精确授权列与实际传播读点分别核对。

| 配置 | 受理边 | 四权限合计 | 无新增授权观察 | 旧目标已有越界 | 额外制作检查 |
|---|---:|---:|---:|---:|---:|
| FS | 53 | 212 | 148 | 60 | 16 |
| BTX | 53 | 212 | 148 | 60 | 16 |
| BTX+ | 53 | 212 | 148 | 60 | 16 |
| MZ | 53 | 212 | 148 | 60 | 16 |
| MC | 109 | 436 | 300 | 132 | 36 |
| HSA | 56 | 224 | 160 | 60 | 16 |
| WM | 107 | 428 | 288 | 136 | 48 |
| AHR | 125 | 500 | 336 | 160 | 84 |
| LL | 53 | 212 | 148 | 60 | 20 |
| 合计 | 662 | 2648 | 1824 | 788 | 268 |

第一条受理边没有前一份受理观察，故每份配置、每种授权有一次未比较旧目标。共 28 个未受理准备步记在 preamble。以上 60 个控制点上未发现 `Action.cardTest`、`Action.keep`、`EffectSupport.keep` 对真边的误剪。旧目标与新目标分别检查同一实参。制作检查取有新增观察且控制点至少 70 或步下标为五的倍数的位置，逐一检查空分配、已给日历、名单正反两序每个长度的部分分配，调用实际 `Session.observations`。只检查已知真路径及该次读值，未据此推定未取的其他动作或模组规则全部通过。

## 席位隔离

[ReviewAccess](ReviewAccess.lean) 从正式 FS 配置前进 14 步，定位 1 席的放置分支。取首行与另一张牌面不同、放置位置相同的原标签。两条真实步在 0、2 单席的授权输入逐字相同，1 席与明示联合各自得到两份不同输入。同一父按第一份输入查询，0、2 单席的完整余域仍含替代牌面，1 席及联合的完整余域已排该行。测试用每条真实路径和两种授权投影单独校核，不把 J 私信提供给求解器。

另以 `request` 正式开局受理 0 单席及明示联合。联合列逐个补上正确席号。七种非法请求分别为撤回联合授权、颠倒联合席序、单席夹带三列、附加幕后配置、初见写入秘密、冒用 J、伪造全零选择组。七次均返回 invalid、空结果且未建立会话。该测试与前述 662 条边的直接 intake 检验分开，后者没有经过 request 对联合列显式席号的额外检查。

## 隔离负测

[ReviewFault.py](ReviewFault.py)只复制相关的已生成 C 文件，保留其他全部原对象。先以[同一组读点](ReviewFault.lean)核对无干预探针与未修改对象完全一致。每种故障另开进程，最多激活一种干预。下列比较不依赖最终游戏键恰好变化。

| 干预 | 原判据与观测到的差异 |
|---|---|
| 制作传播停用 | [单席实录](../example.jsonl)前 24 个原位置均通过正式制作，提前拒绝从 6 降至 0 |
| FS 来源恒未知 | 仅让 `Plot.Context.keep` 返回真，同批提前拒绝也由 6 降至 0 |
| 漏掉反向回唤 | 三个二值轴相邻相等且最后一轴固定，实收缩三次、剩三个值。删去 `dependents` 的回调后收缩一次、剩五个值。两者最终联立均有解 |
| 只留后验核实 | 停掉 `EffectSupport.keep`，补签后同步停用 `Interval.keep`。正式步使目标越界的两次动作在 `Frontier.remaining` 中都未排除，原本均应排除 |
| 两个制作位错删 | 前六条消息对应的 H、F 第一个原位分别可交付同串。令制作守卫恒拒后两个位置均成暂缓，已验键数由 1 变 0。用同一写法的 `writing` 编码及真实完整模式深度 4 进入 `Session.visit` 后仍得 1 键，故检测须落实到两个来源各自的原位。此负测直接给出解码后的票，未跑到天文长度的对角页号 |
| 丢失静默兄弟 | FS 原始首行轨迹的父步 32、控制点 53。从该父的正式原始域构造两条不同且对 0 席全等的后继。截掉完整模式的第一行，保留数从 2 降至 1 |
| 过期排除当成事实 | 取同一实录前 10 条，再收第 11 条。实际追加由 733 个状态增至 1453，重开和追加同得 1 键。仅在第二个版本强行联用旧目标，状态仍为 733，追加变成 0 键，重开保留 1 键 |

### 首个多值域的独立复验

[多值补签](../../../../docs/inverse/joint-choice-signoff.md)采用[联合组序反例](../../../../docs/inverse/joint-choice-cross.md)。对照入口 `0cb6a72f88e90e64481f9a302d1d081ff1b00d63f4df41a09c0df5dc518fedd0` 和 38e0dc56。[先前实测](ChoiceIntervalCases-before.json)在父入口重建前独立复制当时链接响应列出的 135 个非主对象，逐件核对摘要。随后将同一份[验收主体](ChoiceIntervalCases.lean)分别链接这些对象和新入口所列对象。记录保存两次测量的绑定，临时对象已清理。程序的外部协议不接收指定父状态。这项对照固定正式重放到 138 步的父，在它真正执行第 139 步之前观察 `Frontier.remaining`，另跑一波完整前沿验证执行、未访与停点。

[新实测](ChoiceIntervalCases.json)先核 LL 代行者两份制作，再对第 140 步的 7 和 49 个原值逐个执行原始步，以实收各列和同批组验证每个下标的回执。顺序、反序及齐参三目标各从一次成功的整串重放取得。另取第 139 步即全等和第 140 步恰为末行两目标。两处原父、四种权限各查五目标，再在各自正例上把联合选择中的女学生换成该局不存在的医生，合计 42 项。其中两项缺参仅为人工构造的内部目标，未声称来自另一条真史。旧版在全部 42 项保留第 139 步。新版保留 36 项，排掉第 85 行反序及齐参、第 99 行顺序及反序和两项缺参。所有单席均按实际删零投影保留。末行 6 和 48 均有对应真支，组重数与栏位分别核对。

[两个隔离故障](ChoiceIntervalCases.py)的未激活探针与无插桩结果一致。完整轮、快速轮和一波完整前沿各只在未全等时询问多值域。31 个非全等项共 93 次 `Interval.anyChoice` 调用，均在 `remaining` 内。该区间的 Machine 四符号探测无命中。停掉这个判定后 42 项回到旧结果，漏检 6 项。每席分别删零后各自找支持，能拒绝两项缺参，但四个真实的联合冲突全部漏检。此处验证了多值域的授权回执与整组联合，仍需另查无原消息而只有后盘发布才揭示差异的情况。

对照上版的[逐式](ReviewEdges-choice.json)、[逐键](ReviewIndex-choice.json)、[FS 确定段](IntervalCases-choice.json)与[调度](ScheduleTrace-choice.json)。除版本、清单和轨迹摘要外，所有受测实参、读序、各批内计数与 216 条答复均无变化。原四项同答调度故障和 9 条授权开局或拒收检查重跑通过。[七项干预](ReviewFault-choice.json)均被检出。唯一变化在前 10 条目标的旧节点数由 733 降到 13。追加第 11 条后仍为 1453 态并得 1 键。故意沿用旧目标时为 733 态、0 键。下表中此项的旧节点数属于 38e0dc56。

### 再提前四步的实测边界

只读复算使用[正式 AlgebraMain](../../../AlgebraMain.lean)，输入[choice-events.jsonl](../choice-events.jsonl) 的 SHA-256 为 `3d4a74a937e66e95b1f46454f6c2d94b6fd6711aca6a26118c9cd18c7156c5d5`。分别取第 85、99 行制作及紧随其后的 labels。每次先重放 134 步，此后逐原下标取 successors，offset 一律为 0。135 和 137 至 139 各取 size 2 验证恰一项 auto。136 取 size 20，140 取 size 60。对每个到达点取获授权的联合 observeGrouped，先验各席前缀和组共同去头，再查新增位置。

第 135 步各席只增事件“代行者、发生”，两份观察完全相同。第 136 步第 85 行有 0、1、2 三个 J 指派，第 99 行有 00、01、02、10、11、12、20、21、22 九个，顺序固定且同席合法。每项沿 136 至 139 各步仍与第 135 步逐字相同。第 140 步分别得 3×7 和 9×49 个成功子，合计 462 个。每个组的分量恰为该席被指派的次数。所有参数按对应席和该席原槽序逐个相符。00、11、22 各新增一个带 2 的向量，同一席选同卡两次也保留两个回执。故第 85 行若目标为齐参，21 个真后继均矛盾；第 99 行若目标为顺序或反序，441 个后继均矛盾。在 0cb6a72f 的实现中，第一处多值第 136 步只看本行消息与发布，均无冲突，不能从这里预先阻断第 135 步。此项由正式端穷举和实现读点推导，未将该版程序计作跨越两处多值已通过。

### 两处多值域的原位复验

[继续消元补签](../../../../docs/inverse/joint-chain-signoff.md)后，用[同一验收主体](ChainIntervalCases.lean)重建 134 步后的父。先按[462 个合法后继](../../../../docs/inverse/joint-chain-cross.md)重新取正式域，核每个参数、组和观测。对两份制作分别取三种真目标和公告后立即停四个时点，每个时点取联合与三单席，合计 32 个查询条件。测试固定父前沿，完整波在消元之后才可产生第 135 步子。另单测 `Interval.back` 的层界，把两个任务分开观察。

在[原对象记录](ChainIntervalCases-before.json)中，0cb6a72f 对 32 项全保留。与此前相同，在主程序重建前保存了 135 个非主对象的逐一哈希，并另存对应模块接口用于临时复验。首版 dea70acf 的无插桩预演得到 3 个否定。后续入口 `7ec98e3392114f3e6e09536beec0e1e6a612fdc55d3e2c11fdecefc6f42e0816` 的[实测](ChainIntervalCases.json)确认同样的 3 个否定。第 85 行只否定齐参，第 99 行否定顺序和反序。在公告后的 P 检验 R₀ 和 R₄ 均保留，R₅ 已能排掉这 3 个负项。联合顺序在 A 的 0 号指派处保留下标 4，反序则在 1 号指派处保留下标 4。B 的联合齐参在 01、10 的原下标 1、3 各保留第 140 步的 32 号。此处只核该步后的前缀。单席删除不可见槽后的保留位置由[审阅端另按指派和目标枚举](ChainIntervalCases.py)，与真实后继前缀逐项相等。

记录中 `zero` 是三个额外的 R₀ 检查。取第 134 步的目标却把父放在第 135 步，是已越界。取第 135 步目标则是全等。另将第 135 步投影的控制改为终局，专测有余列时的拒绝和无余列时的接受。最后这一项是人工的控制守卫检查，未经可达性证明。旧版三项无条件为真，新版三项依次为假、真、只在立即停时为真。

第二处失活的探针仅在实际 remaining 的调用范围内修改返回，独立 R₀、R₄、R₅ 检查保持原值。该范围内首处、第二处、更后多值域各有 24、50、29 次调用，8 个立即停项均无需询问。关闭第二层后为 24、24、0 次，三项应提前否定的联合目标全部误留。未激活探针与无插桩答复相同，机器四符号检查未命中。这里没有给出全部目标的共同支持界，参见[层界审查](../../../../docs/inverse/joint-chain-cross.md)。

同版[第一处分歧](ChoiceIntervalCases-chain.json)和[FS 确定段](IntervalCases-chain.json)除对象与程序摘要外，与各自上一份记录完全相同。第一处探针仅计最外层多值询问。两项故障针对首层是否放过和仅按首层各席独立询问。新编译结果将 Interval.keep 的返回由原字节变为盒装布尔值，首次沿用旧包装的临时 C 代码未通过编译。核对签名及参数所有权后做了兼容并重新测量。审计脚本之后维护，历史清单和程序摘要应按相应版本核对。

### 逐串高度版与医院事故制作原位

核对[逐串高度补签](../../../../docs/inverse/joint-height-signoff.md)后，入口为 `164b067d5d90e899eed23e95eaac8057270806ad795f315a5ed015e3dbd6a3e2`。[逐边读值](ReviewEdges-height.json) 662 步、235309 个正式调用和读取、135919 个提前调用和读取，与 0cb6a72f 对照除入口和对象清单外逐项相同。[逐键对照](ReviewIndex-height.json)除入口及轨迹摘要外相同。[调度记录](ScheduleTrace-height.json)保留 36 套共 216 次请求、九项授权及四个故障，除入口、清单和插桩源摘要外与上次一致。其后的追加交互独立程序 ScheduleCases 触及脚本的 180 秒外部截止。另跑 ReviewFault，未插桩的 domains、dual、renew、wake、silent、progress 合并进程触及 240 秒外部截止。两次均未得到这部分完成结果。这里的两个时间是新增审查程序的外部看门狗，不能替换项目的发布门槛。

[医院原位审查](HospitalCases.lean)复用[BTX 推导](../../../../docs/inverse/propagation-counter-btx.md)的出牌和 [MC 第 8 例](../../isolated.json)。只在审查侧用完整制作核对实史。每个时点前后分别重开真实 Session，取未改动的原计划，先在普通分配、局外人和日历轴找准原格，取第一种来源写法、姓名与日历排列。以板号加局部地址乘板数定位全局下标 i，交叉检查未删域的 Json、实际压缩串的正式制作和受理初见。H 原 turn 为 3i，F 为 3(i(i+1)/2+i)+1。这里精确取原位，直接调 [Session.candidate](../../../Protagonist/Schedule.lean)。由验收主体中的 original_call 定理对每个 i 和计划证明与 pickSlot 在该 turn 同值。最大受测 F 位置为 166231118257，未执行此前一千多亿次普通调度，也未调用整串求解来代替提前判定。

[隔离插桩](HospitalCases.py)仅在实际 candidate 调用内测量四种授权下的制作判断，若在此范围调用正式制作、开局、原始正规化、执行、入史、步进或回放则中断。另在 [CastStage.select](../../../Protagonist/CastStage.lean) 的两条编译分支分别监测 guard 之后实际 get 完整 Json，在 [Context.keep](../../../Protagonist/ModuleSupport.lean) 和 [eventRows](../../../Protagonist/ModuleEvents.lean) 读取部分赋值深度及表来源。301 组指公告与通过两类因素。其余组按表的 311、312、317 标记。只在临时副本由 eventRows 返回之后、进入联立之前去掉指定组，保留其余正式检查。故障只说明这组关系对所选差集不可缺，不能据此把同组内的每个分句都算作已有正反例。

[第一次测量](HospitalCases.json)中，四个读点各选一对原位，四权限分别验证前后 H/F，共 128 个真实子调用。每个对照项起初与目标同观，收到新证据后真项均留、负项均暂缓，暂缓位置即对应原 turn，负项均未物化完整 Json。去掉相应关系则每个读点四权限的 H 和 F 均误留负项。停用 317 时，BTX 三个读点全部原样，且未生成 317 因素。因为 [316 的出口](../../../Rules/Event.lean) 限定 MC 和有愚者，317 有效对照另用 MC。下表为未停用时最后一次收到拒绝的调用，在此之前各次判定都通过。

| 正式读点 | 目标实录步 | 负项和全局原下标 | 首次拒绝时已给定 |
| --- | --- | --- | --- |
| BTX 301 | 38 → 39 | 医生改为护士当事，332896 | 局外人及日历，未给附参 |
| BTX 311 | 40 → 41 | 交换医生和护士的平民、时间旅者，57740 | 局外人和首个普通槽，日历及附参 |
| BTX 312 | 90 → 91 | 局外人关键人物改为杀手，104656 | 只有局外人，未给日历和附参 |
| MC 317 | 43 → 44 | R7 换 R11，医生改为强迫症、女学生改平民，64885 | 只有制作结构和名单 |

BTX 的保留原位为 59008，MC 为 59845。甲乙首轮同受主死遮蔽，到第二轮七提交，甲走 90 步而乙只走 88 步，全部授权观察相等。这里没有将前一条具体标签史强加给另一原位。第一次测量只对比下一强制步，尤其乙进入 314、MC 另一项进入 315，单步不等本身不能排除更晚的全等。

[补测](HospitalCases-tail.json)从各自同观的停点继续，要求负项在每一步都只有一个正规化原值且尚未全等，直至首次不再相容。每个读点的四种权限均如此。301 的下一步报告未发生，与发生冲突。311 的同时组报告医生死亡，与护士死亡冲突。312 负项从 88 步后依次经 314、316、315、58、41、42、43、44、45，首次新公开为阶段 8，与失败冲突。317 负项经 315、58，报告轮末，与撤下医生不安冲突。两次实测的制作调用记录和停用分组对照逐项相同。由此排除的是这些同观原停点的全部延长。其他同写法的可能路径仍须由来源关系和原始解空间证明处理。

同一版本独立重跑[连续多值](ChainIntervalCases-height.json)、[首个多值](ChoiceIntervalCases-height.json)和[单值](IntervalCases-height.json)。除可执行程序及对象摘要外，与上一轮逐字段相同。第二处分歧失活、整域失活和遗漏组约束、连续段整体放行各自均被检出。逐组的第四层接入范围、旧场景输出行、历史文本差异另见[第四层反查](ReviewFourth.md)。

另将实际对象、程序、输入与验收源复制到临时目录，核对入口及全部审计对象散列后独立诊断。[逐进程回执](Watch-height.jsonl)中 ScheduleCases 和 ReviewFault 的合并无探针进程分别用时 534.438 秒、367.235 秒。此批独立守护上限各 900 秒。复现脚本为 [ReviewWatch](ReviewWatch.py)，从 lean 目录运行 `python -B -X utf8 audit/joint/propagation/ReviewWatch.py --record 新进程记录.jsonl --out 新负测记录.json`。原 180 秒和 240 秒看门狗的失败仍保留。[本批七项隔离故障和九路逐边结果](ReviewFault-height-watch.json)除摘要及 renew 的旧节点数外与 0cb6a72f 相同。旧节点数在正常运行和旧排除污染变体均由 13 变为 1。新节点正常 1453，污染 733。污染后追加未恢复键而重开恢复。用 U 补回被错删的 H、F 时，最终键数仍为 1，原位错删两次照样被识别。

## 队列和旧验收的差异

[调度全称定理](ScheduleTheorems.lean)分别覆盖完整诊断或提前拒绝证书、两段优先项、源版本原序、原位置重数、消费、重核、稳定版逐历史并集和真实协议的回滚。读取相同原串时沿用实际解析、解码错误或完整初始化树。只有解码成功且初见、槽库存或 F2 否定才另存 `Rejected` 证书。证明 `Trace.rejected_once` 验证后续不再有该串解析未中。`ScheduleProtocol.live_resume` 从空会话、任意请求列推导旧优先串已有对应前沿，不靠额外补排。[交互检查](ScheduleCases.lean)对真实 `request` 验证临查、自动记录、旧历史改写被拒、连续追加、跨恢复边界和重开。另用有限空计划检查欠账顺序和 U 的实际语法错误、解码错、F2 早拒及有效串复用。

[RawSupport.original 和 empty](../../../Protagonist/RawProof.lean)直接从真实 Start 和实际解析给出保留与否定，不需要额外的部分行证人。[stable](../../../Protagonist/RawSupport.lean)的全部输入点是同一原文的解码行、授权席序和公开头，合法追加保证这些字段不变。[独立负测](ReviewRaw.lean)将原 `spent` 配置改为三轮并确认正式制作成功，分别给二轮和三轮的真实受理查询。前者因初见拒绝，后者重开后通过。另把第一个主谋槽替为平民，初见相同但槽不合。二者均在同头延长后复用证书，跨头、跨席继承被拒，重开清空旧证书。测试以实际完整票的内容进入 visit，不声称运行到了原串的对角页号。

[额外入口追踪](ScheduleTrace.py)在临时目录从[旧探针](../frontier/Trace.lean)生成适配版。读取位置从 `Init.compute` 移至一次性的 `Init.readWriting`，解析树和提前拒绝按完整原串计数。独立从旧快照按旧前沿去重串数、旧暂缓与未完队尾、新计划 [0, turn) 计算每一次 pick 的四个实参，检查普通游标、串数、已耗恢复项数以及余下的每个版本与原位置。停点用 `ordered`，避免把独立恢复记录和已结清的同一个父计两次。原脚本对每条输入仍执行未插桩答复的逐字节比较、实际调用实参校验和重复检测。

旧 FS/joint 的第六条消息只留下 5 个节点，找不到可删的未访兄弟。旧探针在该位置抛出“缺少未访兄弟”，保留此差异。额外探针截取[同一模组真三席实录](../fixtures/same.json)第九条消息，此时有 733 个节点。原四项污染检测仍须逐一检出且答复逐字节相同，删除一个未访兄弟后须恰余 732 个节点。另有独立的点 53 静默同观负测。

原 [Continuation](../Continuation.lean) 在继承一份优先串后预期下一次直接推进普通游标。现行[核签队列](../../../../docs/inverse/propagation-schedule.md)还要求按新计划复核先前已耗的第 0 位，故这一步只推进恢复序号。另有封闭测试通过修改 `Session.initial` 注入合成家族，新选择器从已证的真实计划 `panels` 解码；任意手工替换未构造相应证明的 initial 不再模拟真实开局。这些差异不能通过删改旧验收门槛处理。

## 独立复核发现与边界

1. 初审发现动作值域比较在排除之前已有 `Label.mk`。现行 [Action](../../../Protagonist/Action.lean) 及 [ActionCards](../../../Protagonist/ActionCards.lean) 先按 mode 取真实已访参数，比较原值列。动作参数本身仍须由实际有限域给出。不能把整行读取后的排除一律算作逐参数生成前的排除。
2. 初审发现早期制作行重用库存来源及名单原序，不能从原始重排写法直接推出 `PartialRead.Extends`。现行 [CastStage](../../../Protagonist/CastStage.lean) 按 `Make.writing` 和来源序号取实写列，按真实商余恢复姓名、日期排列，依 `byDate` 沿日期首个匹配取值。已检查此次代码变化，部分赋值仍按语义库存作支持判定。
3. [Action.keep_execute](../../../Protagonist/ActionRaw.lean) 及 [EffectSupport.exact_effect](../../../Protagonist/EffectSupport.lean) 对真实执行有直接蕴含或等价。原 [Frontier.remaining_complete](../../../Protagonist/Frontier.lean) 只要求执行后前缀相容，故会强迫保留可能永远无法全等的行。详见[确定段补签](../../../../docs/inverse/joint-interval-signoff.md)与[五行反例](../../../../docs/inverse/joint-interval-cross.md)。快速列为子集，不能从快速页为空推出无解。
4. [CastAddress.decode_address](../../../Protagonist/CastAddress.lean) 从真实原页分支成功推出同位解码，保留顺序和原写法。[CastAt.select_kept](../../../Protagonist/CastAt.lean) 定位到 H、F 与恢复页的同一原下标。[CastWire.support](../../../Protagonist/CastWireSupport.lean) 由同址解码和真实合法行消去 `CastSupport`、`Contains`，调用 [dated_sub 与 fixed_sub](../../../Protagonist/CastWireSubset.lean)、[解码行](../../../Protagonist/CastWireDecoded.lean)、[单卡](../../../Protagonist/CastWireCopy.lean)。[CastSelection.selection、initial_iff、before_trigger](../../../Protagonist/CastSelection.lean) 对有 Start 的原 Json 给出同位保留、初见和无触发阶段的等价。任意触发后的 `Reads` 及实际压缩串读回须继续单独核准。八个非 FS 配置的 [address_iff、reject_origin、keep_at_address](../../../Protagonist/ModuleAddress.lean) 识别静默前段、带观察的真实读点及失败所在的某一部分赋值。[ModuleGrant](../../../Protagonist/ModuleGrant.lean) 补了真实作用域和早段的实例，实际出现触发时仍需对每个所问赋值构造同一组 `Requirements`。FS 的 [keep_exact](../../../Protagonist/PlotProof.lean) 右侧仍需同一次真实获配对应的来源路径。对这些前提须独立追查正式表达的实参，不能由原串足够晚到达给出的最终进展反推。
5. 目前不能据本次实测声称 5.1 的逐分句来源、全部实参、所有纯更新后续读取、最早触发点和最小应删应留差集均已闭合。七项污染针对特定实际读点，未遍及所有来源。旧发布门槛、形式化同位证明或其他分项未通过时，以上新增验收不构成发布许可。
