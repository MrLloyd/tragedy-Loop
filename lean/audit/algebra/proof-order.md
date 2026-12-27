# 证明阅读顺序

[逐定理索引](proofs.md)给出量词、依赖、证明边界和复验入口。

[数学定义](../../../docs/math/README.md) → [封闭表达](../../Rules/Round.lean) → [通用执行关系](../../Calculus/Machine.lean) → [正式证明构建根](../../CertifiedRules.lean)。

|问题|独立验收命题|
|---|---|
|合法初态及任意原始前缀保持|[Invariant](Invariant.lean)|
|原始边的存在、唯一性与自动下降|[Progress](Progress.lean)、[History](History.lean)|
|逐席初见、截回、重放及分页|[ReviewPrefix](ReviewPrefix.lean)、[Replay](Replay.lean)|
|有效选择的充要条件|[Effective](Effective.lean)|
|所有最大有效对局有限终止|[Termination](Termination.lean)|

[原始重试](infinite.md)仍可能无限。自然语言转写与运行见证见[审阅总表](release.md)。不得把旧 Model 的辅助命题或有限抽查代入这些全称义务。
