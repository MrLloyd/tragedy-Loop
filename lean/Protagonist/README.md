# 主人公联合求解

从第一轮正常复原发牌结束起，输入本人从初见到当前的完整观察。首次提交可以已经到第二天或以后。支持正式四席 FS、BTX、BTX+、MZ、MC、HSA、WM、AHR、LL，终点为进入决战准备或 C 推理的边，或直接终局。没有经过正常复原、已经出现答题准备发布或进入作答的历史超出范围。无单本特规。

## 运行

构建不会更新发布清单。入口迁移后须重新通过[发布验收](../audit/joint/verification.md)，摘要不符时启动器会停用求解。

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

[可直接运行的三行数据](../audit/joint/example.jsonl)只包含 0 席的初见、消息和查询控制。第一行 open 到第二天的 34 条消息，第二行 append 交到第 35 条的完整记录，第三行 more 继续版本 2。以下示例中 `v` 和 `w` 指前两行各自的 `views[0]`。

```python
{"op":"open",   "audience":"0", "views":[v], "work":1}
{"op":"append", "audience":"0", "views":[w], "work":1, "version":1}
{"op":"more",   "work":1, "version":2}
```

- 单席用字符串 `"0"`、`"1"` 或 `"2"`，只交该席一列。三席联合需确实取得三席完整记录的使用许可，每次 open 或 append 均指定 `"audience":"joint","authorized":true`，views 按 0、1、2 排列。进程持有者负责权限与结果隔离。
- 每列仅有 initial 和 messages，取[正式观察](../../docs/inverse/observation-solver.md)的对应字段。initial 必含 m、loops、days、talk、d、calendar、rules、roles、incidents、secret，其中 secret 为 null。messages 为按原顺序排列的 `[种类,参数数组]`。不用交主持端制作、标签、候选、实际原始步数或其他席的私信。
- choiceGroups 放在请求顶层，与 views 一起取自正向 observeGrouped 的同一前缀。每一行表示同一步各授权席收到的“选择”回执条数。非负整数，列序与 views 相同，整行不能全零，各列总数须与对应回执数相等。总共零条或一条时可省略。单席删掉无本人回执的行。多条回执的老记录要从原对局重取，不能直接合并三份单席列。
- 例中若 0 席先选、1 席后选，联合输入为 `"choiceGroups":[[1,0,0],[0,1,0]]`。若二人同时选则为 `"choiceGroups":[[1,1,0]]`。两案的 0 席单独输入均为 `[[1]]`。同席连续选两次为 `[[1],[1]]`，同时选两次为 `[[2]]`。这里仅列举本段，open 与 append 都要交完整记录。
- work 是正整数。一次工作延伸一个旧命中或核验一个有限地址。地址可能为空，也可能需要展开很多合法路径。额度不表示毫秒、解数或原始边数。
- open 建立新版本。append 需要当前版本、同受众和逐席完整扩展，禁止改动先前的初见、消息或选择组，不能向已提交组中补入另一席。成功后清空旧版结果，优先续走旧证人，同时从根重新覆盖其他可能。more 只传当前版本和额度。每个进程一个会话，首个受理版本为 1。

## 读取答复

|status|处理|
|---|---|
|partial|本版增量 results 可能为空。每项有 key 和 candidate。按版本累计，complete 为 false。即使连收空片段也不能断言无解。|
|contradiction|reason 给出全域冲突。目前只用三席公开初见不一致及 LL 唯一字母分配冲突。修正过去须另开 open。|
|outOfScope|超出查询范围。|
|invalid|输入字段、授权、版本或扩展关系不合要求。|
|failed|本次计算失败。|

后三类不改变原会话。收到更高版本应撤下旧结果。候选是可能的制作，标题和逐日秘密说明归空，公开文字逐字保留，仙人限度是已核实的具体自然数。游戏键按[判同](../../docs/inverse/script-key.md)消去书写次序及可唯一推知的来源写法。同键仅发布一次。无重放日志或策略建议。

## 路径与边界

轮初核对初见、商议与整批复原。① 检查登场，④ 合并暗置、翻开、结算和回收，⑤⑨ 检查强制与可选来源，⑥ 检查声明、私参、回复和完成，⑦ 先判实际发生再逐段核验。正常出口经过⑧才更新队长，提前中断沿正式出口。各步都以原始边为单位，允许在完整发布后查询。

[数学层与适用前提](../../docs/inverse/joint-proof.md) · [实现和验收](../audit/joint/verification.md) · [独立构建、权限及性能](../audit/joint/validation.md) · [六阶段逐项检查](../../docs/inverse/joint-stage-acceptance.md)
