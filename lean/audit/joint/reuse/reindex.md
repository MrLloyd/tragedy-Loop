# 跨定位函数的依赖表还原

本项补[分桶证明](../../../../docs/inverse/joint-reuse-buckets.md)及[独立复核](../../../../docs/inverse/joint-reuse-buckets-check.md)的表级义务。依据[编码前核签](../../../../docs/inverse/joint-reuse-buckets-signoff.md)，只在[验收文件](Reindex.lean)量化定位函数。按架构 02、05 和 ADR-017，不从生产导入验收，也不在程序中新增表迁移、第二条执行链、授权或入口。

- Index 固定实际 Key、BEq、Owner 及依赖项 Cell，独立量化两种 Hashable。cell 由正式结果唯一及证明无关性推出。insert_iff 和 fold_iff 按键相等输运值，刻画折入任意有限列后逐键查到指定格的充要条件。包含重复、同桶异键和底表已有值。
- get_move 对任意表、任意目标定位函数和任意键成立，含查无此项。将原表完整依赖对列折入目标空表可恢复原查找。round_trip 将目标表再倒回原定位后仍逐键相同。writes 保持任意两种有相同初始查找的表在同一有限插入序列后的查找相同。以上均不要求摘要单射，不由摘要反解，物理桶序不作比较。
- 用[真实单步表](../../../Protagonist/StepReuse.lean)的 commit 作只读解释，经 committedScope 它等于当前增量优先的逐键 lookup。request_projection 和 hit_flag 表明真实请求的后继及未中位只依赖此解释。任取有限有序的地址与完整键列，posted 按每次真实 request 收集带依赖类型的回答，finish 取最终试算。stream 对任意定位表，从逐键一致出发，逐请求由 afterScope 证明折入这些回答后仍逐键一致。命中位置也记在验收列内，重复写入同格不会改变解释。replay_projection 因此得到先转换试算表再逐项折入与先做真实试算再转换的逐键等式。对任意前缀同样成立。
- posted 是数学验收中的结果列，没有在执行端重新调用。上述定理固定请求列和同一合法类型范围，不单独证明上游枚举、许可来源、地址唯一性、实际物理次数或耗时。协议失败仍须恢复旧记忆。不能据此换表生命周期或启用。

在项目 lean 目录用 Lean 4.19.0 运行。先在 957f35c 的调用定义上核验十根，传递公理并集为 propext、Classical.choice、Quot.sound。候选构建仍需重新核验。

~~~powershell
lake -f protagonist.toml build Protagonist.StepReuse:olean
lake -f protagonist.toml env lean audit/joint/reuse/Reindex.lean
~~~
