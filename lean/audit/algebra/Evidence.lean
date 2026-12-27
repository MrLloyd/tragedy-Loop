import Lean
import AlgebraMain
import Rules.Termination
import Rules.EffectiveExact
import Rules.PrefixLaws
import Rules.FriendlyReviewSlots
import Rules.ZoneTrace
import Rules.Priority
import Finite.StockTransferLaw
import Finite.BatchOrder
import Space.Exchange

/-! 从当前导入环境读取实际声明、类型和体。证明根另取传递公理。
    只在审阅进程运行，正式入口无此依赖。 -/
open Lean Elab Command

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let proofs := [
    `Rule.reachable_inv, `Rule.reachable_H, `Rule.legal_prefix, `Rule.reachable_progress,
    `Rule.reachable_modes, `Rule.reachable_descent, `Rule.reachable_effective,
    `Rule.effective_well_founded, `Rule.effective_stuck_iff, `Rule.effective_no_infinite,
    `Rule.maximal_ends, `Rule.every_game_ends, `Rule.Friendly.Evidence.reviewed_iff,
    `Rule.Friendly.Evidence.full_scan, `Rule.Friendly.Evidence.Log.witness_history,
    `Rule.Driver.successors_page, `Rule.Driver.pages_join, `Rule.Driver.explicit_exact,
    `Rule.Driver.expanded_replay, `Rule.History.from_log, `Rule.History.cut,
    `Rule.History.launch, `Rule.History.domain, `Rule.Installed.starts,
    `Rule.Invariant.installed_verify, `Rule.Protocol.StateView.read_append,
    `Rule.Machine.deterministic, `Rule.Machine.exclusive, `Rule.Machine.terminal,
    `Rule.Space.Safety.exact_event, `Rule.Space.submit_perm,
    `Rule.Ledger.balance_perm, `Rule.Ledger.any_order, `Rule.SameBatch.preserving]
  let entry := [`main,`Rule.Round.program,`Rule.Round.extra,`Rule.Round.policy,`Rule.Driver.handle,
    `Rule.Driver.serve,`Rule.Machine.step,`Rule.Machine.reviewStep,`Rule.Flow.beginGame]
  for name in proofs ++ entry do
    let some ci := env.find? name | throwError "缺声明 {name}"
    if proofs.contains name && !ci.isTheorem then throwError "非定理 {name}"
    let some body := ci.value? | throwError "无声明体 {name}"
    let axs ← if ci.isTheorem then collectAxioms name else pure #[]
    for a in axs do
      unless [`propext,`Classical.choice,`Quot.sound].contains a do throwError "未许可公理 {name} {a}"
    let mut deps := #[]
    for key in body.getUsedConstants ++ ci.type.getUsedConstants do
      let some i := env.getModuleIdxFor? key | continue
      let m := env.header.moduleNames[i.toNat]!.toString
      if ["Init","Std.","Lean."].any (m.startsWith ·) then continue
      deps := deps.push (m ++ ":" ++ key.toString)
    IO.println <| "受审 " ++ Json.compress (Json.mkObj [
      ("name",toJson name.toString),("theorem",toJson ci.isTheorem),
      ("type",toJson (toString (hash ci.type))),("body",toJson (toString (hash body))),
      ("deps",toJson deps),("axioms",toJson (axs.map Name.toString))])

