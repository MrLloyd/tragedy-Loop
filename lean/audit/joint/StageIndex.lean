import Protagonist.Sources

open Rule Joint.Sources Lean

def main : IO Unit := do
  let start ← IO.monoMsNow
  let table := index Round.program
  let time ← IO.monoMsNow
  let lineage := ["tokens", "loc", "dead", "demands", "meter", "attached", "phase"].map
    fun key => (key,origins table key)
  unless table.length = Round.program.nodes.length do
    throw (IO.userError "正式节点与来源行数量不同")
  unless lineage.all (fun (_,ks) => ["五任意","九任意","七事件","九强制","六友好"].all ks.contains) do
    throw (IO.userError "间接来源漏项")
  let done ← IO.monoMsNow
  IO.eprintln s!"{table.length} 行，索引 {time-start} ms，反查 {done-time} ms"
  IO.println (Json.mkObj [
    ("nodes",toJson table),
    ("library",toJson (compile Round.program.library)),
    ("casting",toJson (compile Casting.library)),
    ("fields",toJson lineage)]).compress
