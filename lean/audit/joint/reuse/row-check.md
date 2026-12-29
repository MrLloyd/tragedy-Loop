# 固定表行内恢复验收

按[核签](../../../../docs/inverse/joint-reuse-signoff.md)和[关系证明第 6 节](../../../../docs/inverse/joint-reuse-relation-proof.md)，本次仅细化[队列验收](queue-check.md)中一次出队的修订。

## 实际调用

[Main](../../../Protagonist/Main.lean) → [serve](../../../Protagonist/Protocol.lean) 的新计划分支 → [Session.start、makePlan](../../../Protagonist/Schedule.lean) → [restrictSlots](../../../Protagonist/Propagation.lean)。无 gains 放行，有则由 inference 取 network 已生成的来源表和同轮配额表，propagate → pump → revise → RowScan.start、finish → advance、step、commit。仍限原 FS 守卫和槽位。输入仅来自原 Query，未增加观察、正向规则、UI 或决策依赖。原始逐边验真不变。

## 证明与额度

- start 以旧分支、当前表和实际余队起步。todo 和 rows 的后缀分别定位当前原子和首个未读行，重复位置不合并。未登记的域原子直接保留，已登记原子的候选行仍检查整行。首个支持即记入 kept 并换原子，无支持耗尽后记入 dropped。两列均逆序暂存。
- frozen 固定旧域、轨迹、表与余队。uncommitted 证明尚有原子时提交仍返回旧分支。advance_add 对任意额度保持整个断点。advance_decode 将暂存列翻转并接上当前后缀与剩余原子的解释，分别对保留和删除证明不变。scan_eq、finish_eq 逐列表还原原 Relation.revise 和原删除过滤式，含顺序、重数、原因和旧轨迹。to_revise 消去余队参数。上述等式不要求 Scoped。
- N 个域位置、R 行时 start_limit 为 N(R+1)。每步至多检查一行，每原子至多 R 次行检查，另留一步结清空后缀。progress 在未完成时严格下降，complete 证明给足即结束。finish_resume 从任意暂停点按剩余界收尾与连续执行相等。pump_rows 将恢复直接代入实际出队，重排和余燃料相等。未改变 pump_add、pump_empty、propagate_complete 的表级结论，M 表仍至多 (N+1)M 次出队。零额度不保证进展。
- [RowCheck](RowCheck.lean) 的 29 条断言覆盖首败次成中断、首行短路、冻结轨迹、重复项、漏登、空行与空行集、空域、自唤醒和旁路。[QueueCheck](QueueCheck.lean) 原 22 条通过。Lean 4.19.0 构建 protagonist 和 Protagonist.Propagation 成功。12 项新增公理检查只见 propext、Quot.sound。原 10 项中 pending_models、propagate_stable、inference_stable 另见 Classical.choice。因真实递推接入扫描等式，pump_projection、pump_add 现在也依赖前两项。

## 仍待验证

仅从 start 在同一固定层、授权、目标和表集内续行。断点不验证版本或任意外造状态。正式调用一次给足内部额度，协议 work 不变。稳定性仍要求 Scoped，network_scoped 只证现有读集，真史进入 Models、来源完备及共同赋值不能由扫描等式推出。

**建表缺口**　network 仍一次生成列表，未保存生成期已扫区间、未扫上界和混合进位位置。此处不涵盖建表暂停、九配置新增接线、独立实现复验、性能或发布。
