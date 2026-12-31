import Protagonist.Action

/-! 2026-12-30 的分项验收，在 lean 目录用 Lean 4.19.0 复算。

    lake -f protagonist.toml build Protagonist.Action
    lake -f protagonist.toml env lean audit/joint/propagation/ActionTheorems.lean
    lake -f protagonist.toml env lean --run audit/joint/propagation/ActionDeck.lean
    lake -f protagonist.toml env lean --run audit/joint/propagation/ActionReplay.lean retry
    lake -f protagonist.toml env lean --run audit/joint/propagation/ActionReplay.lean mz ll
    lake -f protagonist.toml env lean --run audit/joint/propagation/ActionReplay.lean forced isolate move ai
    lake -f protagonist.toml env lean --run audit/joint/propagation/ActionMatrix.lean

    下列 17 项的传递公理均包含于 propext、Quot.sound、Classical.choice。
    ActionDeck 从九种正式初态推进，首席暗置域依次为 64、56、56、64、72、72、80、99、90。
    单席 0 与授权联合各剩 1，另两席保留原域。21 种阵营牌面分别在 AHR 和 LL 实际出牌。
    ActionReplay 在 WM 第 14 步先把八张原实例限至一张，再将 80 种放置限至一组。
    第 38、41 步拒绝前后的同一声明域各从 3 变为 1、2、2、1。第 71 步由 7 变为 7、1、7、1。
    交换逐席消息相同的两条合法历史，MZ 同席两次和同组两项仅席 2、联合能区分，
    LL 跨席同时与先后仅联合能区分。点 23、34、311 的跟随均从 2 收至 1，组数不增加。
    MC 的 AI 第 82 步声明由 2 变为 2、1、2、1，第 89 步调用原域为 1。
    ActionMatrix 的 46 个局部代入均查点 200 的阈值、阶段或轮限、原值和私人实参，
    指定联合目标各剩一项。它们不证明每种代入盘从制作可达，也未逐号复验后续效果。
-/

open Joint.Action

#print axioms published
#print axioms agrees_of_published
#print axioms agrees_of_record
#print axioms keep_execute
#print axioms one_play
#print axioms many_play
#print axioms hidden
#print axioms cardTest_eq
#print axioms left_needed
#print axioms fresh_values
#print axioms pairs_eq
#print axioms words_eq
#print axioms rows_eq
#print axioms fastRows_eq
#print axioms rows_iff
#print axioms fastRows_iff
#print axioms original
