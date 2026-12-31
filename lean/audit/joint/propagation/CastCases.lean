import Protagonist.Protocol
/-! 仅初见时在给定有限制作支上逐下标检验。支作为受测原域提供，
    目标与传播可见信息只由该配置的真实授权初见产生。 -/
namespace Audit.CastCases
open Lean Rule Joint

def check (p : Bool) (msg : String) : IO Unit := unless p do throw <| IO.userError msg

def text (x : Json) (k : String) := (x.getObjValAs? String k).toOption.getD ""

def read (c : Json) (audience : String) : IO Query := do
  let s ← IO.ofExcept (Flow.beginGame Round.program Round.extra c)
  let v ← IO.ofExcept (Protocol.groupedView Round.program s c audience (audience == "joint") 0)
  let j := (v.setObjVal! "audience" (.str audience)).setObjVal! "authorized" (toJson (audience == "joint"))
  let .accepted q ← IO.ofExcept (intake j) | throw <| IO.userError "无初见"
  check (q.target.all (·.msgs.isEmpty)) "越界读"
  return q

def load (c : Json) : IO Structure := do
  let extra := Key.fld c "extra"
  let x ← IO.ofExcept (c.getObjValAs? (List String) "x")
  IO.ofExcept <| Make.loadSlots (text c "m")
    {y := text c "y",x,b := (extra.getObjValAs? Nat "b").toOption,
      added := (extra.getObjValAs? String "added").toOption,
      y2 := (extra.getObjValAs? String "y2").toOption}

def choose (a : String) : IO (String × String) := do
  for item in Make.table Constants.characters do
    if let .pair (.key _ name) (.pair (.many _ _ (.key _ z::_)) _) := item then
      if name == a then return (a,z)
  throw <| IO.userError a

def sample (c : Json) (extra : List String := []) : IO Unit := do
  let plan ← load c
  let qs ← ["0","1","2","joint"].mapM (read c)
  let some base := qs.head? | throw <| IO.userError "无席"
  let board := (Key.items (Key.fld c "roster")).map fun x => (text x "name",text x "origin")
  let additions ← extra.mapM choose
  let seed := {base.seed with board := board ++ additions}
  let roster : Make.Roster := ⟨seed.board,Family.ofList [none],Family.ofList [none]⟩
  let input : SlotRelation.Input := ⟨roster,plan,allowAll⟩
  let w := c.compress
  let k : Session.Ticket := ⟨w,false,0,Session.originalAddress 2⟩
  for q in qs do
    let origin ← IO.ofExcept (Session.start q 1 [])
    let actual ← IO.ofExcept (origin.visit k)
    check (!actual.ruledOut w && actual.saved.any (·.writing == w)) s!"{plan.y} U 误排"
    let other := {q with header := {q.header with days := q.header.days + 1}}
    let before ← IO.ofExcept (Session.start other 1 [])
    let dropped ← IO.ofExcept (before.visit k)
    check (dropped.ruledOut w && dropped.table.entries.isEmpty &&
      dropped.table.decks.isEmpty) s!"{plan.y} U 过晚排除"
    let next ← IO.ofExcept (Session.start other 2 [])
    let reused ← IO.ofExcept (dropped.resume next)
    check (reused.ruledOut w && reused.table.rejected.length == 1) s!"{plan.y} U 证据转移"
  let row := CastStage.dated seed input (seed.calendar.map fun (d,n,t) => (d,n,t,"",""))
  for q in qs do
    check (FirstSupport.keep q row) s!"{plan.y} 初见误排"
    for h in [{q.header with rules := []},{q.header with incidents := []},{q.header with roles := []},
        {q.header with days := q.header.days + 1}] do
      check (!FirstSupport.keep {q with header := h} row) s!"{plan.y} 初见错列漏排"
  let orig := Make.branch seed roster plan 2 allowAll
  let ts := [CastStage.Panel.mk input orig]
  let factors := (Matching.assignments input.graph input.stock true).size
  let days := (CastStage.calendar seed input).size
  let outside := (CastStage.outside input).size
  let ex := (Make.extras seed roster plan 2).size
  let width := (Make.labels input.stock input.stock).size
  let outer := factors * outside * days * ex * width
  let offsets := [0,1,factors,factors * outside,factors * outside * days,
    factors * outside * days * ex,outer,outer * 2,orig.size-1]
  let indices := (offsets.flatMap fun i => (List.range 4).map (i + ·)).eraseDups
  let mut accepted := 0
  let mut excluded := 0
  let mut holes := 0
  for i in indices do
    if i >= orig.size then continue
    let expected := orig.get i
    let valid := expected.any fun j => match Json.parse j.compress with
      | .error _ => false
      | .ok real => (Casting.parse real).isOk
    for q in qs do
      let trial := CastStage.select (CastStage.keep seed 2 (Session.observations q) (FirstSupport.keep q)) ts i
      match trial with
      | some (some j) =>
        check (expected == some j) s!"{plan.y} {i} 原位变化"
        check valid s!"{plan.y} {i} 非法制作未先排除"
      | none | some none =>
        check (!valid) s!"{plan.y} {i} {q.audience} 误排合法原位"
    if valid then accepted := accepted + 1
    else if expected.isNone then holes := holes + 1
    else excluded := excluded + 1
  check (accepted + excluded > 0) s!"{plan.y} 无取值位"
  IO.println s!"{seed.m} {repr extra} 四权限，原位保留 {accepted}，排除 {excluded}，空洞 {holes}"
  (← IO.getStdout).flush

end Audit.CastCases

def main : IO Unit := do
  let data ← IO.ofExcept <| Lean.Json.parse (← IO.FS.readFile "tests/configs.json")
  let cs := Joint.Key.items data
  Audit.CastCases.check (cs.length == 9) "配置不全"
  for c in cs do
    Audit.CastCases.sample c
    if Audit.CastCases.text c "m" == "BTX" then
      Audit.CastCases.sample c ["局外人","模仿犯"]
      Audit.CastCases.sample c ["仙人","大人物"]
