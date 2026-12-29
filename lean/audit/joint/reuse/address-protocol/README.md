# 跨请求试算表验收

在仓库根目录使用 PATH 中的 Lean 4.19.0、Lake、Python 3.12。

~~~powershell
python -B -X utf8 lean/audit/joint/reuse/address-protocol/check.py
~~~

[脚本](check.py)设 LEAN_NUM_THREADS=2，只建 +Protagonist.Protocol:olean 及 SessionCheck、地址和逐票验收依赖。[证明](Proof.lean)位于 Joint.StepReuse.Traversal.ProtocolAudit，逐定理检查类型及传递公理，只许 propext、Classical.choice、Quot.sound。

## 比较对象

依[架构](../../../../../docs/architecture/README.md)第 02、05、09 节及 ADR-017，沿用[限定核签](../../../../../docs/inverse/joint-reuse-row-suffix-signoff.md)第 1.4、1.5 节。[原定义](../../../../../docs/inverse/solution-space.md)要求同一原串和合法整步历史解释单席或明示三席授权列与选择组。正向独占合法性和观察语义。本验收只读同版联合求解器的定义，未改变规则、权限、判同或调度。

Related 要求两侧都无会话，或固定同一 Session，只替换试算表。版本、目标、许可、已录制记录、旧命中、初始化表及游标等完全一致。Same 比较所有键的 delta 优先查值，允许分层、布局、旧票尾各异。[擦表证明](../InitProtocol.lean)不能提供这些票。

## 从一次请求到有限输入

- success 用[逐票证明](../address-eq/Proof.lean)的 runEq 取得同一回复和断面，再用 exactSpan 得到末表 Same 及一段共同的依赖票。两边 newest 均为该段接各自旧尾。完整键、地址、答案、未中位、顺序和重数都保留，最新在前。允许空段。路线由[实际调度](../../../../Protagonist/Schedule.lean)推得。
- moreEq 在整批错误时保留两份旧记忆。handleEq 展开[真实协议](../../../../Protagonist/Protocol.lean)的绑定和条件，逐项核版本、模式、席号、受理、扩展及录制。Sync 要求同错，或同 JSON 且满足 Change。录制只改 recorded。临查、越界、失败保留原记忆。正常重开或追加使用相同新版本和相同输入，追加只把 saved 传作优先项。新计划经 installGrant 重设表，冲突走 blocked。finish 和 replacement 给出成功时整个新会话相同，首批执行后表未必为空。
- requestEq 覆盖解析失败及无效请求。preserved 把四种变化还原为 Related。finite 对任意有限行列归纳，Trace 在每步检查真实 request 的 JSON、压缩字符串、变化与后继关系，不模拟 I/O。Change 列举允许的变化，分支对应见 handleEq 的证明，不能仅从变化反解请求类型。

## 反例和限制

discardDiff 从空表请求一个键，与合并后重开的表逐键相同。前者仅在 delta 有该格，后者在 base 有该格，[discard](../../../../Protagonist/StepReuse.lean) 后该键不同。协议失败保留整个请求前记忆。反过来，仅末表查值相同也不足以比较票，见 coldWarm 的首次未中与再次命中。

本关系不要求会话可达，不能推出外部认证。[许可来源](../GrantCheck.lean)另有前提。未证明失败尝试的内部票、跨重试地址唯一、跨源码或二进制等价、物理执行次数及性能。未独立复审全域规则和发布入口。不签结，不启用。
