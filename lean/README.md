# 四席正向数学模型

正式入口为 [AlgebraMain.lean](AlgebraMain.lean) 编译的 `forward.exe`。它直接求值 [Round.program](Rules/Round.lean)。九种配置共享同一份规则表达、权限检查、求值与证明定义。见[数学稿](../docs/math/README.md)、[验收总表](audit/algebra/release.md)、[可达与终止](audit/algebra/acceptance-reach.md)。

[数学证明阅读顺序](audit/algebra/proof-order.md)按数学义务定位独立验收文件。

## 从仓库根目录运行

Windows x64 使用 [Lean 4.19.0](https://github.com/leanprover/lean4/releases/download/v4.19.0/lean-4.19.0-windows.zip)。本机已解压到 .tools，Lake 5.0.0-6caaee8，无其他包依赖。第一次构建包含全局证明，需要等待。PowerShell 运行以下命令。

```powershell
$env:PATH=(Resolve-Path .tools/lean-4.19.0-windows/bin).Path+";"+$env:PATH
$OutputEncoding=[Text.UTF8Encoding]::new($false)
[Console]::OutputEncoding=$OutputEncoding
$env:PYTHONUTF8="1"
Set-Location lean
lake build
'{"op":"compatible","moves":[["甲",["医生","医院"]],["乙",["医生","都市"]]]}' | .\.lake\build\bin\forward.exe
Get-Content tests/FS.jsonl -Encoding utf8 | .\.lake\build\bin\forward.exe
Get-Content tests/LL.jsonl -Encoding utf8 | .\.lake\build\bin\forward.exe
Get-Content tests/paging.jsonl -Encoding utf8 | .\.lake\build\bin\forward.exe
```

首例同卡不同地返回 false。FS 一致放弃后医生首答错误，J 胜。LL 抽到 ABC，0 号仅收到自己的 A。分页例依次取首队长的前两项及第三项，重放从同一个初态另起分支。

## 协议

标准输入、输出使用 UTF-8，每行一个 JSON 对象。成功仅有 ok，失败仅有 error。句柄从 0 单调分配，失败不分配。原句柄保持有效，向旧句柄提交新选择即可改选。每次启动为独立会话。制作输入见[九配置](tests/configs.json)。LL 省略 d。整数按无损 JSON 整数读取，布尔值独立。

|op|参数及结果|
|---|---|
|validate、initialize|给 config，分别返回 true 或初态句柄|
|enabled、domain|给 id，返回原始模式、控制组、商议组和 labels。domain 在放置点返回 hands、positions 两个因子|
|page、successors|给 id、offset、size。前者仅取标签，后者只执行该页。大域优先用 page|
|step、replay|给 id 和 label 或 labels。原始标签须含 auto。成功返回新 id 与末边 entry，重放失败报告从零开始的日志位置|
|expand|给 id 和选择或抽取的 labels。返回 result 和含自动步的完整 labels|
|observe|给 id、seat（字符串 J、0、1、2）及可选前缀长度 length，返回初见和依序投影的消息|
|observeGrouped|给 id、audience 和可选 length。主人公单席用字符串 0、1、2，三席用 joint 且 authorized 为 true。按同一整步前缀返回 views 和 choiceGroups，格式见[联合请求](Protagonist/README.md#请求)|
|state、outcome|给 id，取完整内部状态含日志、胜者或 null。state 可加 `"layout":"core"` 使用兼容读取，详见[字段映射](audit/algebra/protocol.md)|
|effective、effectivePage|取得按项目裁定筛选的有效域或页，使用和 enabled、page 相同的参数。实际槽值可超过 30，原始选择与重放保持原义|
|solitude、compatible、audit|局部独处、同目标相容和规则包核验，均不推进对局|

席位只用 observe 或 observeGrouped。前者保留原消息列，完整主人公查询用后者取得选择组。其余查询能接触内部信息，进程本身不提供网络访问控制。有效整场终止针对 [F8](../docs/math/foundation/state.md) 定义的路径。原始合法重试仍可能无限。

## 核验

在上面的 lean 目录运行。Python 3.12 仅参与测试和审阅。

```powershell
python -B tests/protocol.py
python -B audit/algebra/queries.py
python -B audit/algebra/verify.py --strict
```

严格检查复建当前入口、声明和证明，复核版本、来源、反查、见证、已保存实测的摘要及变异负测。查看[各专项重跑方法](audit/algebra/release.md)。旧的 audit/check.py、Model、Proof 和 Main.lean 属于旧候选。新程序不导入这些模块。核对旧候选差异时仅使用摘要为 88165639 开头的原二进制。若本机构建缓存已清，可按 [冻结目录](audit/algebra/baseline/README.md) 核对 locked.zip，在空目录解开并构建其中的 lean，将旧 forward.exe 复制为本目录 .lake/build/bin/legacyForward.exe。对照程序不会被正式入口调用。

## 整版回退

发现差异时记录发布摘要、制作、最短前缀及首个差异。旧规则仅供[隔离复验](../docs/architecture/legacy.md)。两个测试入口均使用正式程序。
