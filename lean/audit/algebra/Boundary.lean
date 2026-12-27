import Lean
import Calculus.Verify
import Space.CostExpand
import Space.Exchange
import Space.Completion
import Space.Binding
import Space.CostBound
import Space.SafetyExact
import Calculus.Policy
import Calculus.Book
import Calculus.Collections
open Lean Elab Command

run_cmd do
  let env ← getEnv
  for (name, ci) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let mod := env.header.moduleNames[idx.toNat]!.toString
    unless mod.startsWith "Calculus." || mod.startsWith "Space." do continue
    let some body := ci.value? | continue
    let axs ← if ci.isTheorem then collectAxioms name else pure #[]
    let mut deps := #[]
    for key in body.getUsedConstants do
      let some i := env.getModuleIdxFor? key | continue
      let dep := env.header.moduleNames[i.toNat]!.toString
      if dep.startsWith "Std." || dep.startsWith "Init" || dep.startsWith "Lean." then continue
      deps := deps.push (dep ++ ":" ++ key.toString)
    IO.println <| Json.compress <| Json.mkObj [
      ("name",toJson name.toString), ("module",toJson mod),
      ("type",toJson (toString (hash ci.type))), ("digest",toJson (toString (hash body))),
      ("deps",toJson deps), ("axioms",toJson (axs.map Name.toString))]
