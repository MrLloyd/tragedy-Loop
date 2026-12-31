import Protagonist.PlotActual
import Protagonist.PlotPanelClean

/-! 2026-12-30 的 FS 分项验收，在 lean 目录用 Lean 4.19.0 复算。

    lake -f protagonist.toml build Protagonist.PlotActual Protagonist.PlotPanelClean
    lake -f protagonist.toml env lean audit/joint/propagation/PlotTheorems.lean
    lake -f protagonist.toml env lean --run audit/joint/propagation/PlotReplay.lean

    首组 14 项只见 propext、Quot.sound、Classical.choice。PlotReplay 的 14 条正式重放
    各验三个单席与授权联合。miss 的第 34 步保留职员，第 82 步原表仍留而共同支持排除。
    同日同区两个增量保留两种顺序，后到空神社时首项反删流言。另验满格静默、
    复制三处、友好后、御神木转移、附着活卡、指定日和指定轮登场。
    此处从正式步推到原列提取、来源分配和额度。下文列明制作与 F4 的接入条件。
-/

open Joint.Plot

#print axioms prepare_of_exact
#print axioms extract_iff
#print axioms strict
#print axioms prepare_prefix
#print axioms choices_iff
#print axioms origins_iff
#print axioms period_quota
#print axioms rows_iff
#print axioms parents_iff
#print axioms edges_iff
#print axioms support_iff
#print axioms keep_exact
#print axioms keep_of_other
#print axioms keep_of_prefix

/- 2026-12-31。从原始边和实际声明得到可用额度，至任意停点允许尚未转入 actDone。
   path_of_replay 的逐步前提 StepSource 在末组 step_actual 中证明。 -/
#print axioms Funds.post
#print axioms disposable_fresh
#print axioms unspent_master
#print axioms book_step
#print axioms charged_r6
#print axioms pending_unspent
#print axioms booked
#print axioms funds_step
#print axioms path_of_replay

/- 同一份真实声明、冻结原点、实际入账与全图第五阶段排他。
   Rises 是真实新旧 tokens 中某一版图密严格上升。
   这些定理不以某次可见消息就是该事实作为无条件前提。 -/
#print axioms actor_site
#print axioms offer
#print axioms given_add
#print axioms pending_issued
#print axioms Origin.reach
#print axioms pending_authorized
#print axioms Rises.at_write
#print axioms Rises.source
#print axioms Rises.not_forced
#print axioms Rises.not_death
#print axioms gift_at_five
#print axioms fifth_stage
#print axioms Rises.exclusive
#print axioms Rises.unique

/- F4 正式整盘的旧侧与新侧分别优先使用 settledLoc。第五阶段任意提交前
   已退回 loc。每步只在收到盘差时折入整行变化，冻结旧侧后才对比新侧。 -/
#print axioms panel_rest
#print axioms at_part
#print axioms Joint.ModuleSupport.Delta.display_clean
#print axioms token_value
#print axioms settled_reach
#print axioms loc_at_commit
#print axioms display_live
#print axioms display_extra
#print axioms display_land
#print axioms grid_actual
#print axioms write_slot
#print axioms Aligned.step
#print axioms Aligned.initial
#print axioms Aligned.sites
#print axioms landCopied
#print axioms Aligned.after
#print axioms Aligned.reachable

/- 同一份真实重放到同一条资源分配路径。每步新增的版图若非空则仅有一项。
   path_of_actual 以校验、合法开局、成功重放及授权席为前提。
   外层制作提供 extra.territory、整史 FSCore 与五任意的 AssignmentAt，
   通用 F4 证明提供 Intact。无需另假定盘差同步、增密定位、单步授权或原点。 -/
#print axioms batch_distinct
#print axioms batch_real
#print axioms Aligned.rise
#print axioms step_actual
#print axioms path_of_actual
