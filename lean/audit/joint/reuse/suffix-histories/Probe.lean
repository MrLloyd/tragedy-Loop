import Protagonist.Protocol

/-! 仅用于离线验收。把固定测试批次交给原 request，记录两侧共有的历史字段。 -/
open Lean Rule Rule.Control Rule.Machine Joint

deriving instance ToJson for Frame, Work, Cursor, Mode, Label, Event, State
deriving instance ToJson for Header, Joint.View, Query, Hit

private def snapshotFields (s : Session) : Json :=
  Json.mkObj [("version",toJson s.version),("turn",toJson s.turn),
    ("query",toJson s.plan.q),("recorded",toJson s.recorded),("reason",toJson s.reason),
    ("saved",toJson s.saved),("prior",toJson s.prior)]

def main (args : List String) : IO Unit := do
  let [fixture] := args | throw (IO.userError "需要一条固定样本的验收文件")
  let rows ← IO.FS.lines fixture
  let mut old : Joint.Memory := none
  for line in rows do
    let (next,reply) := Joint.request old line
    let some s := next | throw (IO.userError "没有实况")
    IO.println reply.compress
    IO.println (snapshotFields s).compress
    old := next
