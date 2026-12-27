# Proposal
## Why
公开日历与首轮复原位置已经确定多数制作字段。直接从这些约束构造候选可以免去在任意文本中寻找开局的等待。
## What Changes
- 依据 F1、F2、F4、G5、G6、FAQ 4239b3 和 10bf5e 构造首盘候选并核验完整观察。
- 依用户裁定，求解中忽略标题和事件秘密说明，保留公开名称与说明，仙人限度用自然数变量表示。
- 架构明确每次优化先证明再动代码。不修改正向规则、旧格式、UI 或分席服务。
## Capabilities
### New Capabilities
- `opening-space`：只用授权首盘历史主动生成游戏剧本族。
### Modified Capabilities
无。
## Impact
涉及求解器数学文档、Lean 构造与查询、本地协议及验收。保留旧查询作为基线。
