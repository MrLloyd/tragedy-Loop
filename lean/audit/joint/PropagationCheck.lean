import Protagonist.Propagation
/-! 只把夹具公开视图送入 intake。私有配置及标签仅用于另行调用正式正向步。 -/
open Joint Joint.Support Lean
namespace Audit.Propagation

def check (ok : Bool) (message : String) : IO Unit := do
  unless ok do throw <| IO.userError message

def fixture (name : String) : IO Json := do
  IO.ofExcept (Json.parse (← IO.FS.readFile s!"audit/joint/fixtures/{name}.json"))

def request (j : Json) (seat : String) : Except String Json := do
  let views ← j.getObjValAs? (List Json) "views"
  let visible ← if seat == "joint" then pure views else do
    let some v := views[seat.toNat!]? | throw "缺席"
    pure [v]
  -- 仅 cross 的真实 161 步样本含两个分组，由正式重放取得，不从回执总数猜测。
  let labels ← j.getObjValAs? (List Json) "labels"
  let extra ← if labels.length == 161 && seat == "joint" then do
    let s ← Rule.Flow.beginGame Rule.Round.program Rule.Round.extra (← j.getObjVal? "config")
    let t ← labels.foldlM (Rule.Protocol.takeStep Rule.Round.program) s
    pure [("choiceGroups",toJson (Rule.Protocol.choiceGroups ["0","1","2"] t.log))]
  else pure []
  return Json.mkObj <| extra ++ [("audience",toJson seat),("authorized",toJson (seat == "joint")),("views",toJson visible)]

def readView (j : Json) (seat : String) : IO Query := do
  let .accepted q ← IO.ofExcept ((request j seat).bind intake) | throw <| IO.userError "未受理"
  return q

def people (q : Query) := ((q.seed.board.map Prod.fst) ++ ["神灵","转校生"]).eraseDups

/-- 每一步用整行相容的独立穷举复核替代来源。 -/
def allRows (d : Domain) : List Domain :=
  (d.map Prod.fst).eraseDups.foldr (fun x rows =>
    (d.filter (·.1 == x)).flatMap fun a => rows.map (a :: ·)) [[]]

def rowSat (rs : List Relation) (v : Domain) :=
  rs.all fun r => r.rows.any fun row => row.all v.contains

def verifyTrail (q : Query) (s : Branch) : IO Unit := do
  let (start,rs) := network (people q) (gainsOf q)
  let models := (allRows start.domain).filter (rowSat rs)
  check (!models.isEmpty) "支持表无可行行"
  let mut before := start.domain
  for t in s.trail.reverse do
    let some r := rs.find? (·.reason == t.reason) | throw <| IO.userError "未知删除理由"
    let lost := before.filter fun x =>
      r.vars.contains x.1 && !(r.rows.any fun v => v.contains x && v.all before.contains)
    check (!lost.isEmpty && lost == t.removed) "删除记录与失效行不符"
    before := before.filter fun x => !lost.contains x
    check (models.all (·.all before.contains)) "删掉了可行支持"
  check (before == s.domain && rs.all fun r => r.revise before == before) "未稳定或变更记录不全"
  let rebuilt := propagate rs start
  check (rebuilt.domain == s.domain && (toJson rebuilt.trail) == toJson s.trail) "兄弟分支不一致"

def countSlots (q : Query) (p : Structure) : IO Nat := do
  let some roster := (Make.delayed q.seed).head? | throw <| IO.userError "无常驻名单"
  let f := Make.roles roster p (restrictSlots q) true (fun _ => Family.ofList [()])
  let written := (List.range 24).filterMap f.get
  let faces := written.map fun w => w.1.map fun a => (a.1,a.2.map Slot.front)
  check (faces.eraseDups.length == written.length) "首组页重复或来源排列提前"
  return faces.length

def verify (p : Structure) (name seat : String) (j : Json) : IO Query := do
  let q ← readView j seat
  let n := name == "same"
  let s := inference q
  let expected := match name with
    | "alternate" => []
    | "spent" => [Gain.mk "1" "学校" ["大小姐"]]
    | "miss" => [Gain.mk "1" "学校" ["大小姐"], Gain.mk "1" "学校" ["大小姐"]]
    | "cross" => [Gain.mk "1" "学校" ["大小姐"], Gain.mk "2" "学校" []]
    | _ => [Gain.mk "1" "学校" ["大小姐"], Gain.mk "1" "学校" []]
  check (toJson (gainsOf q) == toJson expected) s!"{name} {seat} ⑤提取错误 {toJson (gainsOf q)}"
  verifyTrail q s
  let active := (people q).filter fun a => s.domain.contains (master,a)
  check (active == if n then ["大小姐"] else people q) s!"{name} {seat} 主谋域错误"
  if n then
    check (s.trail.reverse.map Change.removed ==
      [[(originVar 1,"同区")],[(originVar 0,"流言")],
       ((people q).erase "大小姐").map (master,·)]) "同轮回传链错误"
  else if name == "cross" then
    check (s.trail.map Change.removed == [[(originVar 1,"同区")]]) "跨轮次数错误"
  else
    check s.trail.isEmpty "额外删边"
  for a in people q do
    let allowed := restrictSlots q
    check (allowed p.y p.x a master none == active.contains a &&
      allowed "FS.R2" p.x a master none && allowed p.y ["FS.R5"] a master none &&
      allowed p.y p.x a "传谣人" none) "约束越过适用域"
  let count ← countSlots q p
  check (count == if n then 6 else 24) s!"{name} 传入角色槽错误 {count}"
  if seat == "joint" then
    IO.println s!"{name} 主谋={active} 首批分配={count} 变更={Json.compress (toJson s.trail.reverse)}"
  return q

def atomic (j : Json) : IO Unit := do
  let q ← readView j "joint"
  let config ← IO.ofExcept (j.getObjVal? "config")
  let labels ← IO.ofExcept (j.getObjValAs? (List Json) "labels")
  let mut s ← IO.ofExcept (Rule.Flow.beginGame Rule.Round.program Rule.Round.extra config)
  let atCount := fun (n : Nat) => q.target.map fun v => {v with msgs := v.msgs.take n,counts := []}
  for (l,i) in (labels.take 14).zipIdx do
    let t ← IO.ofExcept (Rule.Protocol.takeStep Rule.Round.program s l)
    if i == 3 || i == 13 then
      let k := if i == 3 then 4 else 9
      check ((visible s "0").length == k) "整边前长度错误"
      check ((visible t "0").length == k+2) "整边后长度错误"
      let one := (atCount (k+1)).take 1
      check (fits one s && !exactView one s && !fits one t && !exactView one t) "半条边误接受"
      check (fits q.target t && exactView ((atCount (k+2)).take 1) t) "整条边误拒绝"
    s := t
  IO.println "正式原始边 4、14，席 0 消息数 4→6、9→11，半条边均未命中"

/-- 限定反向尾点使支持逐个失效。循环没有外因时不能自行删值。 -/
def chains : IO Unit := do
  let vars := (List.range 37).map toString
  let b : Branch := ⟨vars.flatMap (fun i => [(i,"开"),(i,"关")]),[]⟩
  let equal := fun (i j : String) =>
    Relation.mk "相邻相等" [i,j] [[(i,"开"),(j,"开")],[(i,"关"),(j,"关")]]
  let links := (vars.zip vars.tail).map fun (i,j) => equal i j
  let ring := links ++ [equal "36" "0"]
  let lock := Relation.mk "尾点已知" ["36"] [[("36","开")]]
  let goal := vars.map (·,"开")
  for rs in [links,ring] do
    let idle := propagate rs b
    let changed := propagate (rs ++ [lock]) b
    check (idle.trail.isEmpty && idle.domain == b.domain && changed.domain == goal &&
      changed.trail.length == 37 && (propagate rs ⟨goal,[]⟩).trail.isEmpty) "传播深度、环或稳定性"
  let edge := fun (i j : String) =>
    Relation.mk "互斥" [i,j] [[(i,"开"),(j,"关")],[(i,"关"),(j,"开")]]
  let triangle := [edge "0" "1",edge "1" "2",edge "2" "0"]
  let partialDomain : Domain := b.domain.take 6
  check ((propagate triangle ⟨partialDomain,[]⟩).domain == partialDomain &&
    !((allRows partialDomain).any (rowSat triangle))) "局部支持不可替代共同见证"
  IO.println "37 个变量逆传、闭环有因与无因、零变化和三角互斥通过"

def exercise : IO Unit := do
  chains
  let p ← IO.ofExcept (Make.loadSlots "FS" {y := "FS.R3", x := ["FS.R6"]})
  let short ← fixture "spent"
  let parent ← readView short "joint"
  let before := inference parent
  for name in ["same","spent","miss","alternate","cross"] do
    let j ← fixture name
    for seat in ["0","1","2","joint"] do
      let q ← verify p name seat j
      if name == "same" && seat == "joint" then
        check (q.extendsOld parent && !parent.extendsOld q) "追加方向错误"
        let muted := {q with target := q.target.map fun v =>
          {v with msgs := v.msgs ++ [("友好声明",[])]}}
        check (gainsOf muted |>.isEmpty) "友好声明分支误收缩"
    check ((inference parent).domain == before.domain && before.trail.isEmpty &&
           (← countSlots parent p) == 24) "父域被子分支污染"
  atomic (← fixture "same")

end Audit.Propagation
def main : IO Unit := Audit.Propagation.exercise
