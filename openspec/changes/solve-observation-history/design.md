# Design
## Context
剧本含无界文字及自然数。原始历史可含静默段。
## Goals / Non-Goals
覆盖所有合法制作与有限前缀。本次不剪枝。
## Decisions
采用 ADR-010 的可数枚举，复用正向制作、原始转移和可见消息。有限样本无法覆盖任意标题。
## Risks / Trade-offs
每个有限片段可终止，整个枚举不承诺结束。
