import Lean
import Main
import Proof

open Lean Elab Command

run_cmd do
  let env ← getEnv
  for (name, ci) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let mod := env.header.moduleNames[idx.toNat]!.toString
    unless mod.startsWith "Model." || mod.startsWith "Proof." || ["Main","Adapter","Model","Proof"].contains mod do
      continue
    let some body := ci.value? | continue
    let thm := ci.isTheorem
    let axs ← if thm then collectAxioms name else pure #[]
    let deps := body.getUsedConstants.map Name.toString
    IO.println <| Json.compress <| Json.mkObj [
      ("name",toJson name.toString), ("module",toJson mod), ("theorem",toJson thm),
      ("type",toJson (toString ci.type)), ("digest",toJson (toString (hash body))),
      ("deps",toJson deps), ("axioms",toJson (axs.map Name.toString))]
