import Protagonist.GameKey
import Rules.DealLayout
import Protagonist.Matching

/-! 从初见和第一次正常复原创建联合制作。先编址结构、普通行和限度，
    最后编址书写次序。生成项须交给正式 Casting.parse 和原始步核验。 -/
namespace Joint
open Lean Rule

structure Slot where
  front : String
  back : Option String := none
  sources : List (String × Nat) := []
  deriving DecidableEq, Repr, Inhabited

structure Structure where
  y : String
  x : List String
  b : Option Nat := none
  added : Option String := none
  y2 : Option String := none
  slots : List Slot := []
  outsiders : List String := []
  deriving Repr, DecidableEq

namespace Make

def table : V → List V
  | .many _ _ xs => xs
  | _ => []

def lines (m : String) (main : Bool) : List String :=
  (table Constants.rules).filterMap fun v => match v with
    | .pair (.key _ a) (.pair (.key _ k) (.pair (.b b) _)) =>
      if a == m && b == main then some k else none
    | _ => none

def identities (m : String) : List String :=
  (table Constants.identities).filterMap fun v => match v with
    | .pair (.key _ a) (.pair _ (.pair (.key _ k) _)) => if a == m then some k else none
    | _ => none

def events (m name : String) : List String :=
  (table Constants.incidents).filterMap fun v => match v with
    | .pair (.key _ a) (.pair (.key _ k) (.key _ t)) =>
      if a == m && (name == t || k == "MZ.E3") then some k else none
    | _ => none

def slot : V → Except String Slot
  | .pair (.pair (.key _ front) back) (.many .bag _ ss) => do
    let sources ← ss.mapM fun s => match s with
      | .pair (.key _ k) (.n n) => pure (k,n)
      | _ => throw "F2.槽 来源格式"
    let b ← match back with
      | .null _ => pure none
      | .just (.key _ k) => pure (some k)
      | _ => throw "F2.槽 背面格式"
    return ⟨front,b,sources⟩
  | _ => .error "F2.槽 格式"

def fieldRow (m : String) (p : Structure) : Row :=
  [("m",.key "模组" m),("y",.key "规则" p.y),
   ("x",.many .seq Casting.ruleT (p.x.map (V.key "规则"))),
   ("extra.b",(p.b.map (V.just ∘ V.n)).getD (.null .nat)),
   ("extra.added",(p.added.map (V.just ∘ V.key "身份")).getD (.null Casting.roleT))]

def loadSlots (m : String) (p : Structure) : Except String Structure := do
  let row := fieldRow m p
  let read := fun k => query Casting.schema 0 Casting.library ⟨row,[],[],[]⟩ k (.b true)
  let .many .seq _ slots ← read "F2.槽" | throw "F2.槽 类型不匹配"
  let .many .seq _ given ← read "F2.自带身份" | throw "F2.自带身份 类型不匹配"
  let out := (identities m).filter fun r =>
    !(given.contains (.key "身份" r)) && !(m == "BTX+" && r == "因果残片")
  return {p with slots := ← slots.mapM slot, outsiders := out}

def structures (m : String) : List Structure :=
  let ys := lines m true
  let xs := lines m false
  (Rule.Space.injections (if m == "FS" then 1 else 2) xs).flatMap fun x =>
    ys.flatMap fun y =>
      let amounts := if x.contains "FS.R5" then [some 0,some 1,some 2] else [none]
      let others := if x.contains "WM.R11" then (ys.erase y).map some else [none]
      let extra := if x.contains "LL.R9" then [none,some "杀手",some "主谋",some "因果残片"] else [none]
      amounts.flatMap fun b => others.flatMap fun y2 => extra.map fun added => {y,x,b,added,y2}

structure Roster where
  board : List (String × String)
  firstLoop : Family (Option Nat)
  firstDay : Family (Option Nat)

def delayed (s : Seed) : List Roster :=
  let noTime : Family (Option Nat) := Family.ofList [none]
  let gods := if s.board.any (·.1 == "神灵") then [([],Family.ofList [some 1])] else
    [([],noTime),([("神灵","神社")],(Family.range (s.loops-1)).map (some ∘ (·+2)))]
  let transfers := [([],noTime),([("转校生","学校")],(Family.range s.days).map (some ∘ (·+1)))]
  gods.flatMap fun god => transfers.map fun transfer =>
    ⟨s.board ++ god.1 ++ transfer.1, god.2, transfer.2⟩

def boards := Deal.boardNames

def dayChoices (s : Seed) (names : List String) (entry : Nat × String × String) :
    Family (Nat × String × String × String × String) :=
  let (d,title,note) := entry
  Family.ofList <| (events s.m title).flatMap fun code =>
    let incident := ["HSA.E5","HSA.E6","HSA.E7","HSA.E9"].contains code
    (if incident then boards else names).map fun actor => (d,title,note,code,actor)

abbrev Calendar := List (Nat × String × String × String × String)

def calendarJson (ds : Calendar) (dates : List Nat) : List Json :=
  dates.filterMap fun d => do
    let (title,note,event,actor) ← ds.lookup d
    return Json.mkObj [("day",toJson d),("title",.str title),("note",.str note),
      ("event",.str event),("actor",.str actor),("secret",.str "")]

def writing (slots : List Slot) (r : Slot) : Family Slot :=
  let unique := slots.all fun v =>
    v.front != r.front || v.back != r.back || v.sources == r.sources
  let all := (Family.permutations r.sources).map fun rows => {r with sources := rows}
  if !r.sources.isEmpty && unique then
    Family.interleave [all,Family.ofList [{r with sources := []}]]
  else all

def labels (stock rs : List Slot) : Family (List Slot) := Family.seq (rs.map (writing stock))

theorem labels_size {stock rs ts : List Slot} (h : rs.Perm ts) :
    (labels stock rs).size = (labels stock ts).size := by
  unfold labels
  induction h with
  | nil => rfl
  | cons a _ ih =>
    simp only [List.map_cons,Family.seq]
    exact congrArg (fun n => (writing stock a).size * n) ih
  | swap a b xs =>
    simp only [List.map_cons,Family.seq]
    exact Nat.mul_left_comm _ _ _
  | trans _ _ ih hj => exact ih.trans hj

/-- 先交错实质分配、日历和附参，再展开来源的显写、省写与次序。 -/
def assign {α : Type} (rows : Matching.Graph Slot) (stock : List Slot)
    (shrink : Bool) (other : Unit → Family α) : Family (List Slot × α) :=
  let choices := Matching.assignments rows stock shrink
  if choices.size == 0 then Family.ofList [] else
    (choices.prod (other ())).weave (labels stock stock).size
      (fun (rs,a) => (labels stock rs).map (·,a)) (by
        rintro ⟨rs,a⟩ h
        obtain ⟨ys,hy,_,_,eq⟩ := h
        cases eq
        have p := (Matching.describes_assignments _ _ _ _).mp hy
        exact Nat.le_of_eq (labels_size p.1))

def ordinary (a : String) := a != "局外人" && a != "模仿犯"

def roles {α : Type} (s : Roster) (p : Structure) (allowed : AllowSlot) (shrink : Bool)
    (other : Unit → Family α) : Family (List (String × Option Slot) × α) :=
  let names := s.board.map Prod.fst
  let cards := names.filter ordinary
  let stock := p.slots ++ List.replicate (cards.length - p.slots.length) (Slot.mk "平民" none [])
  let domains := cards.map fun a =>
    (a,stock.filter fun v => allowed p.y p.x a v.front v.back)
  let sorted := domains.mergeSort fun a b => a.2.length ≤ b.2.length
  let outside := if names.contains "局外人" then p.outsiders.map fun k =>
    [("局外人",some (Slot.mk k none []))] else [[]]
  let copy := if names.contains "模仿犯" then [("模仿犯",none)] else []
  if cards.length < p.slots.length then Family.ofList [] else
    let extras := fun _ : Unit => (Family.ofList outside).prod (other ())
    (assign (sorted.map Prod.snd) stock shrink extras).map fun (xs,o,z) =>
      (((sorted.map Prod.fst).zip (xs.map some)) ++ o ++ copy, z)

def cardJson (board : List (String × String)) (rs : List (String × Option Slot)) (name : String) : Json :=
  let r := (rs.lookup name).join
  let role := r.map fun v => Json.mkObj [("front",.str v.front),("back",toJson v.back)]
  let area := if name == "手下" then none else board.lookup name
  Json.mkObj [("name",.str name),("role",role.getD .null),("origin",toJson area),
    ("sources",toJson ((r.map Slot.sources).getD []))]

def extras (s : Seed) (r : Roster) (p : Structure) (cap : Nat) : Family Json :=
  let names := r.board.map Prod.fst
  let targets := Family.ofList (if names.contains "模仿犯" then (names.erase "模仿犯").map some else [none])
  let places := Family.ofList (if names.contains "大人物" then boards.map some else [none])
  let limit := if names.contains "仙人" then (Family.range (cap+1)).map some else Family.ofList [none]
  let common := p.slots.length < (names.filter ordinary).length
  let t := Family.ofList (if s.m == "BTX+" && common then (names.erase "局外人").map some else [none])
  let params := limit.prod (targets.prod (t.prod (places.prod (r.firstLoop.prod r.firstDay))))
  params.map fun (n,c,e,z,g,d) => Json.mkObj
    [("b",toJson p.b),("t",toJson e),("added",toJson p.added),("copy",toJson c),
     ("territory",toJson z),("limit",toJson n),("loop",toJson g),("day",toJson d),("y2",toJson p.y2)]

def branch (s : Seed) (r : Roster) (p : Structure) (cap : Nat) (allowed : AllowSlot)
    (shrink := true) : Family Json :=
  let names := r.board.map Prod.fst
  let cast := roles r p allowed shrink fun _ =>
    (Family.seq (s.calendar.map (dayChoices s names))).prod (extras s r p cap)
  if cast.size == 0 then Family.ofList [] else
    let order := (Family.permutations (s.calendar.map Prod.fst)).prod (Family.permutations names)
    let base := [("m",Json.str s.m),("seats",toJson 4),("talk",toJson s.talk),
      ("special",.str ""),("loops",toJson s.loops),("days",toJson s.days),
      ("title",.str ""),("y",.str p.y),("x",toJson p.x)] ++
      (s.d.toList.map fun d => ("d",toJson d))
    (cast.prod order).map fun ((rs,ds,ex),dates,ns) =>
      Json.mkObj (base ++ [("calendar",toJson (calendarJson ds dates)),
        ("roster",toJson (ns.map (cardJson r.board rs))),("extra",ex)])

end Make

def prepare (s : Seed) : Except String (List Structure) :=
  (Make.structures s.m).mapM (Make.loadSlots s.m)

def allowAll : AllowSlot := fun _ _ _ _ _ => true

def assemble (s : Seed) (plans : List Structure) (cap : Nat) (allowed : AllowSlot)
    (shrink := true) : Family Json :=
  let choices := (Make.delayed s).flatMap fun roster =>
    plans.map fun p => Make.branch s roster p cap allowed shrink
  Family.interleave (choices.filter (·.size != 0))

def Make.noHermit (s : Seed) : Bool :=
  (Make.delayed s).all fun r => !(r.board.map Prod.fst).contains "仙人"

theorem Make.noHermit_iff (s : Seed) :
    Make.noHermit s = true ↔ ∀ r ∈ Make.delayed s, "仙人" ∉ r.board.map Prod.fst := by
  simp [Make.noHermit]

theorem assemble_zero (s : Seed) (ps : List Structure) (allowed : AllowSlot)
    (shrink : Bool) (h : Make.noHermit s = true) (c : Nat) :
    assemble s ps 0 allowed shrink = assemble s ps c allowed shrink := by
  have branches : ∀ r ∈ Make.delayed s, ∀ p : Structure,
      Make.branch s r p 0 allowed shrink = Make.branch s r p c allowed shrink := by
    intro r hr p
    have absent := (Make.noHermit_iff s).mp h r hr
    have ex : Make.extras s r p 0 = Make.extras s r p c := by
      simp only [Make.extras, List.contains_iff_mem, absent, if_false]
    simp only [Make.branch, ex]
  simp only [assemble]
  congr 2
  rw [List.flatMap_def, List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro r hr
  simp only [branches r hr]

def generateWhere (s : Seed) (cap : Nat) (allowed : AllowSlot) : Family Json :=
  match prepare s with
  | .ok plans => assemble s plans cap allowed
  | .error _ => Family.ofList []

def generate (s : Seed) (cap : Nat) : Family Json := generateWhere s cap allowAll

theorem assemble_exact (s : Seed) (ps : List Structure) (cap : Nat) (allowed : AllowSlot)
    (shrink : Bool) (j : Json) :
    (assemble s ps cap allowed shrink).describes j ↔
    ∃ r ∈ Make.delayed s, ∃ p ∈ ps, (Make.branch s r p cap allowed shrink).describes j := by
  simp only [assemble,Family.interleave,Family.weave,Family.ofList,id_eq]
  constructor
  · rintro ⟨f,h,hf⟩
    obtain ⟨r,hr,hp⟩ := List.mem_flatMap.mp (List.mem_filter.mp h).1
    obtain ⟨p,hm,rfl⟩ := List.mem_map.mp hp
    exact ⟨r,hr,p,hm,hf⟩
  · rintro ⟨r,hr,p,hp,h⟩
    let f := Make.branch s r p cap allowed shrink
    obtain ⟨i,hi,_⟩ := (f.exact j).mp h
    exact ⟨f,List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨r,hr,
      List.mem_map.mpr ⟨p,hp,rfl⟩⟩,by simp; omega⟩,h⟩

end Joint
