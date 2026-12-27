import Rules.Round
import Rules.Protocol

/-! 核验工具。逐项导出正式装配中可还原的值，只依赖 Lean 表达。 -/
open Lean Rule Rule.Machine

deriving instance ToJson, FromJson for Control.Frame, Control.Block, Offer, Machine.Exit, Effect, Node

def line [ToJson α] (tag : String) (x : α) : IO Unit :=
  IO.println (Json.arr #[toJson tag,toJson x]).compress

def checked [ToJson α] [FromJson α] [DecidableEq α] (tag : String) (x : α) : IO Unit := do
  let j := toJson x
  let .ok y := fromJson? (α := α) j | throw (IO.userError ("无法还原 " ++ tag))
  unless y = x do throw (IO.userError ("还原不同 " ++ tag))
  line tag j

def main : IO Unit := do
  let p := Round.program
  let .ok () := verify p | throw (IO.userError "正式静态检查失败")
  let .ok () := inspectPolicy p Round.policy | throw (IO.userError "有效域静态检查失败")
  for (k,v) in [("characters",Constants.characters),("actions",Constants.actions),
    ("incidents",Constants.incidents),("rules",Constants.rules),("identities",Constants.identities)] do
    checked "constant" (k,v)
  checked "policy" Round.policy
  checked "schema" p.schema
  checked "initial" Deal.initialWrites
  checked "base" (Flow.seed ++ Round.extra)
  checked "publish" p.publish
  for f in p.library do checked "formula" f
  for n in p.nodes do checked "node" n
  checked "catalogue" Rule.Event.catalogue
  line "size" (p.library.length,p.nodes.length)
