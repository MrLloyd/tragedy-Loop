# 按模板批量查询有限片段

[inverse_batch.py](inverse_batch.py) 只负责生成输入并合并结果。每个组合都交给 `solver.exe` 的 `scan`，由 Lean 判定合法性、匹配观察历史并生成剧本键。批大小只决定每次发送几个配置。全部组合提交完仍返回 `complete: false`。未列出的配置和其他深度的历史没有查过，空片段不能证明无解。

## 复现

在本目录使用 PowerShell、Python 3.12 和项目 Lean 环境。下例从 [FS 样例](tests/FS.jsonl) 取一份开局观察，改变剧本标题和事件秘密说明。两者都是隐藏字段，初见无法区分。重复的标题用于检查跨批判同。

```powershell
lake build forward
lake -f solver.toml build
$OutputEncoding = [Text.UTF8Encoding]::new($false)
[Console]::OutputEncoding = $OutputEncoding
$start = Get-Content tests/FS.jsonl -Encoding utf8 -TotalCount 1
$responses = @($start; '{"op":"observe","id":0,"seat":"0"}') | .\.lake\build\bin\forward.exe
$request = @{
  template = ($start | ConvertFrom-Json).config
  fields = @(
    @{path=@("title"); values=@("甲","乙","甲")}
    @{path=@("calendar",0,"secret"); values=@("一","二","三")}
  )
  audience = "0"
  history = ($responses[1] | ConvertFrom-Json).ok
  depth = 0
}
$request | ConvertTo-Json -Depth 40 -Compress | python -B inverse_batch.py --batch-size 2
python -B -X utf8 Inverse/inverse_batch_test.py -v
```

预期 `submitted` 为 9，`keys` 含 6 个不同的字符串，`complete` 为 false。测试含四项独立单测和一项双程序联测，未构建 solver 时联测会标为跳过。

## 接口边界

使用 `python -B inverse_batch.py request.json` 从 UTF-8 文件读取单个 JSON 对象，省略文件名时从标准输入读取。可指定正整数 `--batch-size`，默认 16。整数请直接写十进制整数，避免经浮点数转换。脚本在独立进程中取消 Python 的十进制位数限制，请只处理可信本地输入。

|字段|含义|
|---|---|
|template|正向协议的配置对象。需要变化的字段须已存在，可直接替换整个子对象或数组。|
|fields|字段数组。每项的 path 用字符串选对象键、从 0 开始的整数选数组项。路径非空且互不重复、互不包含。values 是备选 JSON 值数组。|
|audience|字符串 0、1、2 或 team。|
|history|该席截至当前的完整 observe 结果，取 ok 内的 initial 和 messages。team 仅供获授权汇总三席信息时使用，按 0、1、2 排列同一前缀的三份观察。|
|depth|精确的原始步数，非负整数。0 只检查初见，正值仅检查该层。不可见步骤也计数，不能直接用消息条数确定。|

按 fields 顺序做笛卡尔积，最后一项变化最快。fields 为空时只提交模板。任一 values 为空时提交数为 0，也不会请求 Lean 校验历史。脚本向同一求解进程逐批发送 UTF-8 JSON 行，保留每个剧本键首次出现的顺序。输入错误、批次报错或进程异常时脚本以非零退出，不把之前的批次当作成功结果返回。

模板和剧本键均可能含隐藏字段，只供本地分析。不要把真实秘密配置当作主人公已知条件，也不要把键直接传到分席界面。
