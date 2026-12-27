# F8 段序、真实时标与提交来源

2026-12-26。所有结论从实际 `Flow.beginGame Round.program Round.extra c` 和 `Machine.Reach Round.program first s` 推出。入口取任意协议制作，下游使用统一单步，无额外成功前提。

|分量|证据|
|---|---|
|段序与最后一层|[EventProgressBounds](../../Rules/EventProgressBounds.lean) 的 `reachable_segments` 和 [EventProgressEnd](../../Rules/EventProgressEnd.lean) 的 `unreachable_last`，详见[事件核验](events.md)|
|实际历史|[EventSourcePrior](../../Rules/EventSourcePrior.lean) 的 `reachable_prior` 逐条检查 `eventStart` 在写入时不晚于前缀长度，每个历史快照中的 `used` 都没有重号|
|来源表|[EventSourceHistory](../../Rules/EventSourceHistory.lean) 的 `reachable_used` 从全部实际单步证明已登记来源号无重，且只在取得新号后才会到达登记入口。[EventSourceList](../../Rules/EventSourceList.lean) 的 `reachable_sources` 对未登记、登记与清空后的所有可达状态都证明待提交号无重|

[EventSources](../../Rules/EventSources.lean) 逐节点核对表达与出口，单个来源分为先取号后提交和同一边直接取号。另核五强制、七段、九附身与九参数的批量来源。条件式需从真实选中的出口推导使用了取号分支。对强制、复活、触发和即时死亡的读写检查覆盖预写和提交两个时点。[EventFresh](../../Finite/EventFresh.lean) 的 `fresh_exact` 以实际序列折叠给出首号，至少为当前历史长度，且严格超过每个旧号。`block_nodup` 对同批任意长度成立。

16:17:36 传递依赖检查，`reachable_used`、`reachable_sources`、`reachable_prior`、`reachable_segments`、`unreachable_last` 和 `reachable_moves` 仅引入 Lean 标准的 propext、Classical.choice、Quot.sound。复核时在 lean 目录执行 `lake build Rules.EventSourcePrior`。请求归属和筹码安全另验。

## 伤亡归属与死时再入

16:20:34 修改 G7 两处已处理请求的生命周期。异界人完成死亡批后进入友好后段时清除 `deathRequests`，巫师选择升槽另领来源号前同样清除已结请求。童谣从当下活卡和公开目标重建自己的死亡袋，复活、转附和恢复外层友好也不回读早先死亡袋。16:27:59 执行 `tests/Friendly.lean` 的两项异界人能力，另以 FS 异界人和男学生同区、异界人 6 友构造前缀，声明第一项后逐步运行至友好后段与友好完成。前者死亡袋非空，后者为空，死者表相同，后者历史前缀逐项等于前者。完整友好局部复核覆盖 37 名角色的 46 项参数和巫师、提线木偶、童谣、LL.B 及 EX。

16:36:55 [EventRank](../../Rules/EventRank.lean) 的 `repeat_reduces` 逐一核对 12 个死时再地址。对任意合法制作的可达状态及真实单步，如果目标再次回到同一地址，出口条件给出布道者计数大于 1，提交表将计数减 1。该证明保留玩家可选的放弃和移动两类标签。

16:50:45 [EventKeyReach](../../Rules/EventKeyReach.lean) 的 `reachable_requests` 推出 `Pending` 的伤亡来源条件。按[全部出口](../../Rules/EventKeyGraph.lean)区分保留、复原、清空、实际写入及条件写入。对单来源验证每个请求的第一分量恰为本批号。九强制和六段事件按实际选择的行回溯请求及批次编号。对五、九任意的未选中分支，结合出口条件区分原值为空与日末主死；离开仍允许保留的地址前请求必须为空。结果允许无目标的主人公死亡和任意重数，不从提交成功倒推归属。

`lake build Rules.EventKeyReach Rules.EventRank` 通过，`#print axioms` 对上述两个定理均仅给出 propext、Classical.choice、Quot.sound。
