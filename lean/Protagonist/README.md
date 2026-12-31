# 主人公联合求解

可先查仅有初见、各列均空的记录。从第一轮正常复原发牌结束起，输入本人从初见到当前的完整观察。首次提交可以已经到第二天或以后。支持正式四席 FS、BTX、BTX+、MZ、MC、HSA、WM、AHR、LL，终点为进入决战准备或 C 推理的边，或直接终局。没有经过正常复原、已经出现答题准备发布或进入作答的历史超出范围。无单本特规。

## 运行

当前工作树另含[第五层联合传播](../audit/joint/propagation/README.md)。追加会先用新目标续算旧命中写法，再逐票复核已耗地址，最后推进普通页。因此某次 `more` 可以已消费工作但普通游标未增加。当前发布清单没有签发这一构建，摘要不符时启动器会拒绝运行。校验和复算方式见[入口与证据](../audit/joint/propagation/Calls.md)。

**当前源码含未发布的增量求解改动。** [第六步验收](../audit/joint/history-verification.md)与[启动复验](../audit/joint/verification.md)对应此前封存的程序。仅构建不会更新发布清单，下面的启动命令要求程序与清单摘要一致。见[本次验收](../audit/joint/frontier/README.md)。

Windows x64，仓库本地 Lean 4.19.0，Python 3.11 以上。根目录执行以下 PowerShell。首次构建只需前五行。最后一行将示例的三个请求按顺序交给同一进程。

```powershell
$env:Path = (Resolve-Path .tools/lean-4.19.0-windows/bin).Path + ";" + $env:Path
$OutputEncoding = [Console]::OutputEncoding = [Text.UTF8Encoding]::new($false)
Push-Location lean
try { lake -f protagonist.toml build protagonist } finally { Pop-Location }
if ($LASTEXITCODE -ne 0) { throw "联合求解构建失败" }
Get-Content -Encoding utf8 lean/audit/joint/example.jsonl | python -B -X utf8 lean/Protagonist/run_protagonist.py
```

持续交互用 `python -B -X utf8 lean/Protagonist/run_protagonist.py`。启动器仅核对[启用标记和摘要](../audit/joint/release.json)，随后启动本地 `protagonist.exe`。标准输入、输出为 UTF-8，每行一个 JSON 对象。启动失败在标准错误给出原因并非零退出。停用时只报告故障。退出后游标、缓存、已发键和版本均丢弃，重开只需再次提交授权历史。

## 请求

[单席三行示例](../audit/joint/example.jsonl)只包含 0 席的初见、消息和查询控制。第一行 open 到第二天的 34 条消息，第二行 append 交到第 35 条的完整记录，第三行 more 继续版本 2。以下示例中 `v` 和 `w` 指前两行各自的 `views[0]`。

```python
{"op":"open",   "audience":"0", "views":[v], "work":1}
{"op":"append", "audience":"0", "views":[w], "work":1, "version":1}
{"op":"more",   "work":1, "version":2}
```

- 单席用字符串 `"0"`、`"1"` 或 `"2"`，只交该席一列。三席联合需确实取得三席完整记录的使用许可，每次 open 或 append 均指定 `"audience":"joint","authorized":true`，views 按 0、1、2 排列。进程持有者负责权限与结果隔离。
- 单席每列交 initial 和 messages，联合每列另加字符串 seat，依次为 0、1、2。对正式 observeGrouped 的 views 按其原始顺序附 seat，禁止重排。初见与消息取[正式观察](../../docs/inverse/observation-solver.md)的对应字段。initial 必含 m、loops、days、talk、d、calendar、rules、roles、incidents、secret，其中 secret 为 null。messages 为按原顺序排列的 `[种类,参数数组]`。不用交主持端制作、标签、候选、实际原始步数或其他席的私信。
- choiceGroups 放在请求顶层，与 views 一起取自正向 observeGrouped 的同一前缀。每一行表示同一步各授权席收到的“选择”回执条数。非负整数，列序与 views 相同，整行不能全零，各列总数须与对应回执数相等。总共零条或一条时可省略。单席删掉无本人回执的行。多条回执的老记录要从原对局重取，不能直接合并三份单席列。
- 例中若 0 席先选、1 席后选，联合输入为 `"choiceGroups":[[1,0,0],[0,1,0]]`。若二人同时选则为 `"choiceGroups":[[1,1,0]]`。两案的 0 席单独输入均为 `[[1]]`。同席连续选两次为 `[[1],[1]]`，同时选两次为 `[[2]]`。这里仅列举本段，open 与 append 都要交完整记录。
- work 是正整数。一次工作处理一份继承的原始写法（含它的各条路径），或核验一个有限地址。地址可能为空，也可能需要展开很多合法路径。额度不表示毫秒、解数或原始边数。
- open 建立新版本。append 需要当前版本、同受众和逐席完整扩展，禁止改动先前的初见、消息或选择组，不能向已提交组中补入另一席。成功后清空旧版发布结果，继承旧版已算节点、未处理的分支和下一个地址。优先续算有旧证人的写法，随后处理其他已开始的写法。同目标追加也要对本版核实后再发布。more 只传当前版本和额度。每个进程一个会话，首个受理版本为 1。

## 求解时间与测试截止

正式求解器和[启动器](run_protagonist.py)不设求解时限。即使单项工作超过 5 秒，也继续计算。耗时不会触发剪枝、丢弃历史或改变正确性判定。正常查询按 `work` 分批返回，收到 `partial` 后用同版本 `more` 续算。分批返回不意味着已经穷尽解空间。

只有测试程序可以给样本设置截止时间。例如[性能复测](../audit/joint/reuse/suffix-paths/README.md)中的 5 秒截止只限制该项测量。到点未命中记为测试中止，不能判定无解、搜索完成或求解错误。正确性对照需要比较双方实际完成的相同工作。

## 查询和历史

[三席示例](../audit/joint/history-example.jsonl)以版本 1 开局，临查不提交，②结束后自动查询产生版本 2，③只记录，再 more 续版本 2。

open 和 append 可选 mode。省略时为 normal，明确查询所交记录。首次只交初见时，各列 messages 都是空数组，此时不要求 LL 字母。除初见外，首次查须有完整手牌发布。

- temporary 只计算一份独立快照，正常版本、已发键、待查地址和记录均不变。结果带 temporary=true 和 version=null，不能混入当前版本或用 more 续临查。对更长快照可重交完整记录并增加 work。
- auto 在 append 时依[可见边界](Boundary.lean)判读，明确的③逐张和⑧交替只记录，返回 recorded 并保持正常版本。后续 append 仍须含已记录前缀。more 继续上次求解的目标。其余时点查完整输入。boundary 是按已交付观察提供的提示，不是对隐藏阶段的断言。
- 交付端按[边界表](../../docs/inverse/joint-increment-boundaries.md)提交实际到达的发布。包括②结束、④跟随前已结清的实移、⑥成功或拒绝及其反馈、⑦有预定时判定和发生后实际出口。消息不足以区分时直接查所交记录。空日、提前中断不补造后续。

[调度器](Schedule.lean)按原始写法保存[搜索进度](Frontier.lean)。例如同一角色在两条解释中盘面相同，一条已经用过轮限能力，另一条尚未使用。对外只发一个键，内部两条路径、完整状态和日志都保留。追加后从各自停点继续。旧观察在一次发布的中途截断时，已经越过消息末尾的分支也保留，补齐后重新比对。选择[共同整步](FrontierCut.lean)时只用授权列及分组，无法切开时保留该分支此前可用的工作。

继承队列清空后按首层提示、结构页和原串页轮转。快速页遇到完全匹配的停点可暂停，保留尚未尝试的标签，完整原串页会核对静默后继及剩余标签。已计算的根、正规形和边不重新求值。重新比较旧日志、扫描队列和过滤结果仍有开销。深层原串页可能很晚才到，内存随已生成的历史增长。每批结果的顺序和首次出现在哪一批都可能改变。详见[数学依据](../../docs/inverse/joint-frontier.md)。

## 读取答复

|status|处理|
|---|---|
|partial|本版增量 results 可能为空。每项有 key 和 candidate。按版本累计，complete 为 false。即使连收空片段也不能断言无解。|
|recorded|只追加记录，正常查询目标及版本不变。|
|contradiction|reason 给出全域冲突。目前只用三席公开初见不一致及 LL 唯一字母分配冲突。修正过去须另开 open。|
|outOfScope|超出查询范围。|
|invalid|输入字段、授权、版本或扩展关系不合要求。|
|failed|本次计算失败。|

后三类不改变原会话。收到更高版本应撤下旧结果。候选是可能的制作，标题和逐日秘密说明归空，公开文字逐字保留，仙人限度是已核实的具体自然数。游戏键按[判同](../../docs/inverse/script-key.md)消去书写次序及可唯一推知的来源写法。同键仅发布一次。无重放日志或策略建议。

## 路径与边界

轮初核对初见、商议与整批复原。① 检查登场，②③④ 核对暗置、翻开、实移、跟随、结算和回收，⑤⑨ 检查强制与可选来源，⑥ 检查声明、私参、回复和完成，⑦ 先判实际发生再逐段核验。正常出口经过⑧才更新队长，提前中断沿正式出口。各步都以原始边为单位，允许在完整发布后查询。

[本次历史和键差分](../audit/joint/frontier/history.txt) · [第六步历史差分](../audit/joint/history-cases.md) · [逐规则复验](../audit/joint/rule-verification.md) · [数学层与适用前提](../../docs/inverse/joint-proof.md) · [实现和验收](../audit/joint/verification.md) · [独立构建、权限及性能](../audit/joint/validation.md) · [六阶段逐项检查](../../docs/inverse/joint-stage-acceptance.md)

[第五层与第四层对接复核](../audit/joint/propagation/Connection.md)列出当前入口的证明条件、原位实参、复编命令和验收范围。
