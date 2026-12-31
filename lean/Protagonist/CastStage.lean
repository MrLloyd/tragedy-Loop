import Protagonist.FirstSupport
import Protagonist.PlotSupport

/-! 制作因子在选择完整写法前按原地址读取。新限制只返回暂缓，绝不改原基数。 -/
namespace Joint.CastStage
open Lean Rule SlotRelation

abbrev Given := List (String × Slot)
abbrev Observe := Structure → List String → Given → Option Make.Calendar → Option Json → Bool

structure Panel where
  input : Input
  candidates : Family Json

def panels (s : Seed) (ps : List Structure) (allowed : AllowSlot) (cap : Nat) :=
  ((Make.delayed s).flatMap fun r => ps.map fun p =>
    Panel.mk ⟨r,p,allowed⟩ (Make.branch s r p cap allowed)).filter (·.candidates.size != 0)

def original (ts : List Panel) := Family.interleave (ts.map Panel.candidates)

theorem original_eq (s : Seed) (ps : List Structure) (a : AllowSlot) (c : Nat) :
    original (panels s ps a c) = assemble s ps c a := by
  unfold original panels assemble
  have eq (ts : List Panel) :
      (ts.filter (·.candidates.size != 0)).map Panel.candidates =
        (ts.map Panel.candidates).filter (·.size != 0) := by
    rw [List.filter_map]
    rfl
  rw [eq]
  simp [List.map_flatMap,List.map_map,Function.comp_def]

/-- 缓存只冻结未删域。等式字段由 Lean 内核检查，运行时擦除。 -/
structure Pool (s : Seed) (ps : List Structure) (a : AllowSlot) (cap : Nat) where
  items : List Panel
  correct : items = panels s ps a cap

def pool (s : Seed) (ps : List Structure) (a : AllowSlot) (cap : Nat) : Pool s ps a cap :=
  ⟨_,rfl⟩

def atPage (ts : List Panel) (i : Nat) : Option (Panel × Nat) := do
  if i ≥ (original ts).size then none else
    let t ← ts[i % ts.length]?
    let k := i / ts.length
    if k < t.candidates.size then some (t,k) else none

theorem atPage_eq (ts : List Panel) (i : Nat) :
    (atPage ts i).bind (fun (p,k) => p.candidates.get k) = (original ts).get i := by
  simp only [atPage,original,Family.interleave,Family.weave,Family.ofList,List.length_map,
    List.getElem?_map,id_eq]
  split
  · rfl
  · cases h : ts[i % ts.length]? with
    | none => rfl
    | some t =>
      by_cases lt : i / ts.length < t.candidates.size <;> simp [lt]

def select (guard : Input → Nat → Bool) (ts : List Panel) (i : Nat) :
    Option (Option Json) := do
  let (t,k) ← atPage ts i
  if guard t.input k then (t.candidates.get k).map some else some none

theorem retained (guard : Input → Nat → Bool) (ts : List Panel) (i : Nat) (j : Json)
    (hit : select guard ts i = some (some j)) : (original ts).get i = some j := by
  rw [← atPage_eq]
  unfold select at hit
  cases h : atPage ts i with
  | none => simp [h] at hit
  | some p =>
    obtain ⟨t,k⟩ := p
    cases e : guard t.input k <;> simp [h,e] at hit ⊢
    exact hit

theorem survives (guard : Input → Nat → Bool) (ts : List Panel) (i : Nat) (j : Json)
    (hit : (original ts).get i = some j)
    (ok : ∀ t k, atPage ts i = some (t,k) → guard t.input k = true) :
    select guard ts i = some (some j) := by
  rw [← atPage_eq] at hit
  unfold select
  cases h : atPage ts i with
  | none => simp [h] at hit
  | some p =>
    obtain ⟨t,k⟩ := p
    simp [h] at hit
    simp [ok t k h,hit]

/-- 每一次 support 先固定相同的头值。只对本次剩余图作容量反证。 -/
def path (observe : Given → Bool) (one : String → Slot → Bool)
    (basis : List Slot) (acc : Given) :
    List (String × List Slot) → List Slot → Nat → Nat → Option Given
  | [], stock, i, code =>
    if stock.isEmpty && i == 0 && code == 0 then some [] else none
  | (a,row)::tail, stock, i, code => do
    let rest := tail.map Prod.snd
    let heads := Matching.supported row rest stock true
    let x ← heads[i % heads.length]?
    let acc' := (a,x)::acc
    let left := stock.erase x
    guard (observe acc' && !Matching.rejects rest left)
    let spell := Make.writing basis x
    let raw ← spell.get (code % spell.size)
    guard (one a raw)
    let next ← path observe one basis acc' tail left (i / heads.length) (code / spell.size)
    return (a,raw) :: next

def fronts (xs : Given) := xs.map fun (a,x) => (a,x.front)

def parameter (extra : Json) (k : String) := (extra.getObjValAs? String k).toOption

def known (s : Seed) (p : Structure) : Row :=
  Make.fieldRow s.m p ++
    [("seats",.n 4),("talk",.n s.talk),("special",.key "文本" ""),
      ("loops",.n s.loops),("days",.n s.days),
      ("d",(s.d.map (V.just ∘ V.n)).getD (.null .nat)),("dProvided",.b s.d.isSome),
      ("title",.key "文本" ""),("extra.y2",(p.y2.map (V.just ∘ V.key "规则")).getD
        (.null Casting.ruleT))]

def day : Nat × String × String × String × String → V
  | (d,title,note,k,a) => .pair (.n d) (.pair (.key "文本" title) (.pair (.key "文本" note)
      (.pair (.key "事件" k) (.pair (.key "当事人" a) (.key "文本" "")))))

def card (g : Input) (given : Given) (a : String) : V :=
  let role := given.lookup a
  let origin := if a == "手下" then none else g.roster.board.lookup a
  let sources := ((role.map Slot.sources).getD []).map fun (k,n) => V.pair (.key "规则" k) (.n n)
  let face := role.map fun r => V.just (.pair (.key "身份" r.front)
    ((r.back.map (V.just ∘ V.key "身份")).getD (.null Casting.roleT)))
  .pair (.key "卡" a) (.pair (face.getD (.null Casting.faceT)) (.pair
    ((origin.map (V.just ∘ V.key "区域")).getD (.null Casting.areaT))
    (.many .seq Casting.sourceT sources)))

def extraFields (extra : Json) : Row :=
  Casting.extras.filterMap fun (k,t) =>
    if ["b","added","y2"].contains k then none else
    let v := match t with
      | .key tag => (parameter extra k).map (V.key tag)
      | .nat => (extra.getObjValAs? Nat k).toOption.map V.n
      | _ => none
    some ("extra." ++ k,(v.map V.just).getD (.null t))

def fixed (s : Seed) (g : Input) (given : Given) (ns : List String)
    (ds : Make.Calendar) (ex : Json) : Row :=
  known s g.p ++ extraFields ex ++
    [("roster",.many .seq Casting.castT (ns.map (card g given))),
     ("calendar",.many .seq Casting.dayT (ds.map day))]

def byDate (ds : Make.Calendar) (dates : List Nat) : Make.Calendar :=
  dates.filterMap fun d => (ds.lookup d).map (d,·)

def accepted (r : Row) := CastFilter.allow (CastFilter.tests (SlotValid.view r))

theorem read_kept {t r : Row} (frame : PartialRead.Extends (SlotValid.view t) (SlotValid.view r))
    (valid : Casting.Valid r) : accepted t = true := PartialRead.allowed frame valid

def dated (s : Seed) (g : Input) (ds : Make.Calendar) : Row :=
  ("calendar",.many .seq Casting.dayT (ds.map day)) :: known s g.p

/-- 固定一张获配卡即可检查少女、属性、拒绝、当事人等条件。
    另一面、模仿与来源仍沿正式 fixedOK 和 F2.复制的实参。 -/
def localTest (r : Row) : V → Bool :=
  let s := SlotValid.view r
  match eval SlotValid.deps s SlotValid.unitRow Casting.slots with
  | .error _ => fun _ => true
  | .ok z => fun a =>
    let env := [("实际获配",a),("累计.实际获配",.b true),("槽表",z)] ++ SlotValid.unitRow
    match eval SlotValid.deps s env Casting.fixedOK with
    | .ok (.b false) => false
    | _ => true

def headOK (g : Input) (one : V → Bool) (xs : Given) : Bool :=
  match xs with
  | [] => true
  | (a,r)::_ => one (card g [(a,r)] a)

def outside (g : Input) : Family Given :=
  Family.ofList (if g.names.contains "局外人" then g.p.outsiders.map fun k =>
    [("局外人",Slot.mk k none [])] else [[]])

def calendar (s : Seed) (g : Input) := Family.seq (s.calendar.map (Make.dayChoices s g.names))

/-- 先分离原制作用的三个低位轴，余商才是来源写法和日期、姓名排列。 -/
def keep (s : Seed) (cap : Nat) (observe : Observe) (first : Row → Bool)
    (g : Input) (index : Nat) : Bool := Id.run do
  let p := g.p
  let test := observe p g.names
  if !accepted (known s p) || !g.possible || !test [] none none then return false
  let choices := Matching.assignments g.graph g.stock true
  let other := index / choices.size
  let os := outside g
  let some alt := os.get (other % os.size) | return false
  if !test alt none none then return false
  let rest := other / os.size
  let ds := calendar s g
  let some days := ds.get (rest % ds.size) | return false
  let es := Make.extras s g.roster p cap
  let base := choices.size * (os.size * (ds.size * es.size))
  let width := (Make.labels g.stock g.stock).size
  let code := index / base % width
  let order := (Family.permutations (s.calendar.map Prod.fst)).prod (Family.permutations g.names)
  let some (dates,ns) := order.get (index / (base * width)) | return false
  let ordered := byDate days dates
  let partialRow := dated s g ordered
  if !first partialRow || !CastFilter.verdict (SlotValid.view partialRow) "F2.日历" ||
     !test alt (some ordered) none then return false
  let some ex := es.get (rest / ds.size % es.size) | return false
  let one := localTest partialRow
  let check := fun given => test given (some ordered) (some ex)
  if !headOK g one alt || !check alt then return false
  let i := index % choices.size
  let some xs := path check (fun a v => one (card g [(a,v)] a))
      g.stock alt g.sorted g.stock i code | return false
  return accepted (fixed s g (xs ++ alt) ns ordered ex)

end Joint.CastStage
