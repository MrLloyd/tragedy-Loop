# 主人公解空间与增量求解

[数学定义](../../docs/inverse/solution-space.md) · [观察权限](../../docs/inverse/observation-solver.md) · [剧本判同](../../docs/inverse/script-key.md) · [验证记录](verification.md) · [未来方向](../../docs/inverse/future.md)

## 从根目录复现

Windows x64，PowerShell，项目 Lean 4.19.0。以下例子用正向程序生成初见，并把两种候选写法作为额外访问起点。真实使用时只传已获授权的观察和自行构造的假设，不读取主持端的秘密配置。

```powershell
$env:PATH=(Resolve-Path .tools/lean-4.19.0-windows/bin).Path+";"+$env:PATH
$OutputEncoding=[Text.UTF8Encoding]::new($false)
[Console]::OutputEncoding=$OutputEncoding
Set-Location lean
lake build
lake -f solver.toml build
$start = Get-Content tests/FS.jsonl -Encoding utf8 -TotalCount 1
$obs = @($start; '{"op":"observe","id":0,"seat":"0"}') | .\.lake\build\bin\forward.exe
$c = ($start | ConvertFrom-Json).config
$first = $c | ConvertTo-Json -Depth 30 -Compress
$c.title = "另一剧本"
$second = $c | ConvertTo-Json -Depth 30 -Compress
$request = @{
  op = "solve"
  audience = "0"
  history = ($obs[1] | ConvertFrom-Json).ok
  starts = @($first, $first, $second)
  stage = 1
}
$result = $request | ConvertTo-Json -Depth 40 -Compress | .\.lake\build\bin\solver.exe | ConvertFrom-Json
$result.complete
$result.configs.title
```

依次输出 False、FS、另一剧本。重复起点只计一解。若要对一批字段组合做实验，见[模板示例](../inverse_batch.md)。

## 只用公开首盘构造候选

[构造与证明](../../docs/inverse/construction.md) · [规则推导](../../docs/inverse/opening-rules.md) · [共享核验与机证边界](../../docs/inverse/shared-checks.md) · [九配置样例](opening_test.py)

`opening` 无需候选剧本。输入 `history` 是从初见至第一轮正常复原发布完毕的授权观察，包含首队长、商议、发牌，以及该席收到的所有私信。末条是第一次手牌。只有角色位置截图、初见或更晚的观察不能代替这个截点。单席用字符串 `"0"`、`"1"`、`"2"`，授权联合查询用 `"team"`，联合输入为同一时点的三份历史。此操作不读取或改写增量会话。

以下 PowerShell 示例在 lean 目录用 FS 样例的正常复原生成 0 席观察。只有前两行中载入的正向程序测试数据提供给 forward，solver 收到的游戏信息仅有 0 席观察。

```powershell
$sample = Get-Content tests/FS.jsonl -Encoding utf8
$opening = ($sample[1] | ConvertFrom-Json).labels[0..3]
$opening[2].pick.arg.vote.giveUp = $false
$replay = @{op="replay"; id=0; labels=$opening} | ConvertTo-Json -Depth 30 -Compress
$lines = @($sample[0]; $replay; '{"op":"observe","id":1,"seat":"0"}') | .\.lake\build\bin\forward.exe
$h = ($lines[2] | ConvertFrom-Json).ok
$q = @{op="opening"; audience="0"; history=$h; offset=0; limit=2}
$page = $q | ConvertTo-Json -Depth 50 -Compress | .\.lake\build\bin\solver.exe | ConvertFrom-Json
$page.total
$page.next
$page.configs
```

本例输出 44300、2 和两份模板。字段含义如下。

- `offset` 为从零开始的构造下标，默认 0。`limit` 为本次检查的正数个候选，默认 20。按上一页 `next` 取下页，直到 null。相同版本、视角及历史下下标稳定。大整数使用能无损处理的 JSON 客户端。
- `total` 为**通过完整制作和历史核验前**的结构候选数。核验后可能少于 limit，甚至空页，仍要按 next 翻页。只有 FS 示例的特定条件使 44300 个候选全部通过。片段仍为 `complete:false`。
- `keys` 为首盘族键，`configs` 是逐一对应的模板。顶层标题与日历条目的秘密说明不在输出中。日历条目的 title、note 原样保留。仙人的 `extra.limit` 返回字符串 `"X"`，表示任意自然数含 0。它与请求的页宽 limit 无关。
- 旧 `solve`、`begin`、`scan` 和正向程序仍使用具体制作。若要核验某个实例，补上空字符串的顶层 title 和各日 secret，并对适用模板将 X 代入所需的自然数。仅取一个具体值不能代表后续所有可能性。示例见测试的 `assert_fs_witnesses`。
- 默认仅枚举指定构造页。可选 `round` 为 JSON 自然数，额外并入原始第 d 条对角线用于核验，不受页宽限制，不改变 next。独立操作 `op=round` 的下标仍为十进制字符串。首盘请求拒绝 starts、configs。
- 按页查询只生成当前区间的具体分配。同一请求内，两条副线反序时可共用槽表和制作检查，输出仍保留各自顺序。每个合法候选仍按正式规则重放。公开字段、公开日历和全部授权消息相等时共用观察核验，不跨请求合并隐藏状态。大模组的完整枚举可能很慢。

## 从第一轮盘面续算

[数学定义与完备性](../../docs/inverse/incremental.md)取第一轮复原完成后的全部观察为 H₀。请使用同一个 solver.exe 进程，每行发一个 JSON 对象。以下示意中的变量取调用方已经取得的正式观察，实际联测见 [首盘及登场例](incremental_test.py)。

```python
# ask 见 regression.py，solver 是保持打开的子进程。
first = ask(solver, op="begin", audience="0", history=opening, stage=4, starts=texts)
later = ask(solver, op="advance", audience="0", history=updated, stage=10)
deeper = ask(solver, op="advance", audience="0", history=updated, stage=12)
```

- `begin` 与 `solve` 字段相同，成功后建立或替换一个进程内会话。示例的 4 是特定 FS 样例的搜索阶段，其他配置可能不同。通用入口允许任意合法格式的观察，包括初见。程序不会把初见、首条盘面或任意截断当作完整的首轮复原。
- `advance` 继续使用同一受众和起始表，不能再传 `starts`。传入含新增消息的**全部历史**，允许历史不变、阶段不变。阶段是非递减的绝对枚举预算，不能据此推断游戏已经走过几步。程序逐席核对规范初见和消息前缀。修改过去请重开。失败保留上次成功会话，普通查询不改变进度，退出进程即释放。
- 首盘未出现的角色仍可在合法制作中。要在小阶段观察各情况，可像测试中那样将无二人、仅神灵迟到、仅转校生、两者都有的完整假设分别写入 `texts`。不会自行改写某一个起始文本补齐其他版本。全域靠原来的对角线覆盖。
- 复用命中处和深度边界的全部状态，已展开处保留投影。输出与同阶段 `solve` 的成功键集合一致，顺序、代表写法和发现错误的时机不保证一致。未访问子树可推迟检查。会话会占用更多内存。

## 调用

[solver.exe](../.lake/build/bin/solver.exe) 从标准输入逐行读取 UTF-8 JSON，每行返回一个对象。独立求解用 `Inverse.stage a h starts d`，增量求解用 `Inverse.Incremental.atStage cache h d`，其中 h 取 `normalizeHistory` 成功值。两种入口都先检查已访问项的错误，再用 `Inverse.keys` 输出键和代表。

- `solve` 需要 `audience`、`history`、自然数 `stage`。可选 `starts` 为任意配置 JSON 文本数组。省略时为空，仍访问全部 n+k≤stage 的格。额外文本分别访问深度 0 至 stage。固定输入递增 stage，各次结果取集合并即全解。每次重算，不持有跨请求状态。
- `audience` 取字符串 0、1、2 或 team。单席 history 为正式 observe 的 ok 对象，含 initial 和 messages。team 是同一时点按 0、1、2 排列的三份对象，仅限联合授权。服务是本地分析工具，没有做用户认证。禁止向单席开放未授权的联合结果。
- `round` 只算一条对角线，字段 round 为十进制字符串。`cell` 只算一格，用十进制字符串 index 和自然数 depth。`encode` 只需 text 字符串，返回对应 index。`scan` 用配置对象数组 configs 和自然数 depth 计算恰好该深度的片段。这些深度均计入不可见原始步，不能从消息数反推。
- 正常片段的 keys 与 configs 逐位对应，前者为剧本键，后者为一份合法写法。只对同一视角和同一完整历史的片段按键取并。历史更新后读取新答案。两者含假设中的隐藏信息，不向玩家泄露真实配置或证人日志。非法制作或无法解析的枚举文本没有合法路径。请求错误、观察计算错误等返回 error。进程异常、资源不足或没有完整回包均按失败处理。
- 所有片段均为 `complete:false`。当前编码按每个字符 32 位构造自然数，正常配置的下标通常已有数千位。直接从 0 逐轮访问在现实时间内几乎只会遇到无效文本。可用 starts、cell 或 scan 直接验证关心的区域。大分支上的逐层展开也会耗尽内存。此基线不提供时限内穷尽、一般无解判定或实际可用的全局候选总数。

## 复验

仍在 lean 目录执行。独立 Lake 文件确保正式正向构建和封存校验保持原样。

```powershell
python -B -X utf8 Inverse/regression.py
python -B -X utf8 Inverse/incremental_test.py -v
python -B -X utf8 Inverse/opening_test.py -v
# 全页复核耗时更长，按机器配置调整进程数
python -B -X utf8 Inverse/opening_fs_audit.py --workers 6
python -B -X utf8 Inverse/inverse_batch_test.py -v
lake -f solver.toml build Inverse.Check
lake -f solver.toml env lean Inverse/Check.lean
lake -f solver.toml env lean Inverse/SharedTest.lean
python -B -X utf8 audit/algebra/verify.py --strict
Set-Location ..
python -B -m unittest discover -q
.\openspec.cmd validate solve-observation-history --strict
.\openspec.cmd validate add-incremental-solutions --strict
.\openspec.cmd validate construct-opening-space --strict
.\openspec.cmd validate share-opening-checks --strict
```
