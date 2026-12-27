import Adapter
open Lean Forward

def main : IO Unit := do
  let raw ← IO.FS.readFile "tests/configs.json"
  let .ok (.arr rows) := Json.parse raw | throw (IO.userError "JSON")
  unless rows.size == 9 do throw (IO.userError "配置数")
  let mut checked := []
  for j in rows do
    let .ok c := Wire.decode j | throw (IO.userError s!"解析失败 {j.compress}")
    checked := c.m :: checked
    for d in [none,some 0,some 1,some 2] do
      let input := {c with d}
      let expected := if c.m == "LL" then d.isNone else d == some 0 || d == some 1
      unless (validate input).toOption == (if expected then some input else none) do
        throw (IO.userError s!"{c.m} {d} {repr (validate input)}")
      match initializeGame input with
      | .error why =>
        if expected then throw (IO.userError "合法制作未初始化")
        if c.m != "LL" && d.isNone && why != .absent "d" then throw (IO.userError "缺开关诊断")
      | .ok s =>
        unless expected do throw (IO.userError "非法制作有初态")
        let reset := {s with now := (restore input s.now).1}
        for i in allSeats do
          for t in [s,reset] do
            let some (v,_) := observe t i 0 | throw (IO.userError "初见丢失")
            unless v.d == d && v.m == c.m do throw (IO.userError "复原改变开关")
    unless (validate {c with loops := 2^100}).toOption.isSome do throw (IO.userError "大数")
    unless (validate {c with seats := 3}).toOption.isNone do throw (IO.userError "人数")
    unless (validate {c with x := []}).toOption.isNone do throw (IO.userError "缺 X")
    unless (validate c (some "证据")).toOption.isNone do throw (IO.userError "未定")
    if ["MC","AHR"].contains c.m then
      let noSrc := {c with roster := c.roster.map fun (a : Casting) => {a with sources := []}}
      unless noSrc.missing.isSome do throw (IO.userError "槽来源")
    IO.println s!"{c.m} 通过"
  unless checked.eraseDups.length == 9 && modules.all checked.contains do
    throw (IO.userError "缺模组")
