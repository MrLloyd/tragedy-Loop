import Model
open Forward
def allCast : Config := {(default : Config) with
  m := "FS", x := ["FS.R5"], calendar := [⟨1,"自杀","","FS.E5","医生",""⟩]
  roster := Tables.characters.map fun t => ⟨t.name,some Config.common,some "学校",[]⟩}

def testCore (a : String) : Core :=
  let xs := Tables.characters.map Character.name
  let z := if a == "巫女" then "神社" else "学校"
  let loc := xs.map (·,z)
  let tokens := xs.flatMap fun t => [((t,"友"),9),((t,"不安"),9),((t,"密"),1)]
  let b : Board := {loc,tokens,territory := some z,dead := [if a == "职员" then "医生" else "职员"],zones := [(⟨.hero 0,"禁止移动",1,by decide⟩,.used)]}
  {loop := 2,day := 1,phase := "6",board := b,records := [(⟨2,1,"7"⟩,⟨"发生",["FS.E5","1","1","医生"]⟩)]}

def main : IO Unit := do
  let mut count := 0
  for card in Tables.characters do
    let a := card.name
    let p := testCore a
    for ((limit,once),idx) in card.abilities.zipIdx do
      let key := toString (idx+1)
      let v := (friendly allCast p "0" [a,key]).head?
      let some (.choice "友好" (_::_::_::later::args)) := v | throw (IO.userError (a ++ key ++ " 缺可用参数"))
      let r := friendlyPart allCast p "0" a key later args
      if r.rs.isEmpty && r.moves.isEmpty && r.messages.isEmpty && r.todo.isEmpty && r.follow.isNone && r.writes.isEmpty then
        throw (IO.userError (a ++ key ++ " 未生成效果"))
      let done := p.record [⟨"完成",["0",a,key]⟩]
      if unused done "0" a (idx+1) || unused done "J" a (idx+1) == once then
        throw (IO.userError (a ++ key ++ " 阶段或轮次数错误"))
      let laterDay := {done with day := 2}
      if unused laterDay "0" a (idx+1) == once then throw (IO.userError (a ++ " 次日错误"))
      if !(unused {done with loop := 3} "0" a (idx+1)) then throw (IO.userError (a ++ " 次轮错误"))
      let b := {p.board with tokens := [((a,"友"),limit)]}
      if !authorized allCast b "0" a (idx+1) then throw (IO.userError (a ++ " 达标拒绝"))
      if limit > 0 && authorized allCast {b with tokens := [((a,"友"),limit-1)]} "0" a (idx+1) then
        throw (IO.userError (a ++ " 未达标许可"))
      let (_,msgs) := declareUse allCast p "0" ([a,key,"学校",later] ++ args)
      if msgs.map Message.audience != [allSeats,["0"]] then throw (IO.userError (a ++ " 声明受众"))
      count := count+1
  IO.println s!"{Tables.characters.length} 张角色，{count} 项友好通过"
