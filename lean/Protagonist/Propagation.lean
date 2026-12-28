import Protagonist.Input
import Protagonist.Casting

/-! 每项关系的行只含它读取的变量，不物化全局赋值。分支为不可变值。
删除值只在所有支持行均已失效时发生，冲突条件随本次分支保存。 -/
namespace Joint.Support
open Lean

abbrev Atom := String × String
abbrev Domain := List Atom

structure Relation where
  reason : String
  vars : List String
  rows : List Domain
  deriving Repr

def Relation.support (r : Relation) (d : Domain) (x : Atom) :=
  r.rows.find? fun row => row.contains x && row.all d.contains

def Relation.revise (r : Relation) (d : Domain) : Domain :=
  d.filter fun x => !r.vars.contains x.1 || (r.support d x).isSome

def Models (v : Domain) (r : Relation) : Prop :=
  ∀ x ∈ v, x.1 ∈ r.vars → ∃ row ∈ r.rows, x ∈ row ∧ row ⊆ v

theorem preserve {r : Relation} {v d : Domain} (sub : v ⊆ d) (ok : Models v r) :
    v ⊆ r.revise d := by
  intro x hx
  apply List.mem_filter.mpr
  refine ⟨sub hx,?_⟩
  by_cases t : x.1 ∈ r.vars
  · obtain ⟨row,mem,incl,valid⟩ := ok x hx t
    have all : row.all d.contains = true := List.all_eq_true.mpr fun y hy => by
      simpa using sub (valid hy)
    have e : (r.support d x).isSome = true := by
      simp only [Relation.support, List.find?_isSome, List.any_eq_true]
      exact ⟨row,mem,by simp [incl,all]⟩
    simp [e]
  · simp [t]

structure Change where
  reason : String
  removed : Domain
  deriving Repr, ToJson

structure Branch where
  domain : Domain
  trail : List Change := []
  deriving Repr

def revise (b : Branch) (r : Relation) : Branch :=
  let d := r.revise b.domain
  if d.length == b.domain.length then b else
    ⟨d,⟨r.reason,b.domain.filter (fun x => !d.contains x)⟩ :: b.trail⟩

/-- 按变量建立倒排。失效后只把受影响的关系重新入队。 -/
def dependents (rs : List Relation) (vars : List String) : List Relation :=
  rs.filter fun r => r.vars.any vars.contains

def pump (rs : List Relation) (b : Branch) (queue : List Relation) : Nat → Branch
  | 0 => b
  | fuel+1 => match queue with
    | [] => b
    | r::tail =>
      let c := revise b r
      if c.domain.length == b.domain.length then pump rs b tail fuel
      else pump rs c (tail ++ dependents rs (c.trail.head?.toList.flatMap fun e => e.removed.map Prod.fst)) fuel

def propagate (rs : List Relation) (b : Branch) :=
  pump rs b rs ((b.domain.length + 1) * rs.length)

theorem pump_safe {v : Domain} {rs : List Relation} (ok : ∀ r ∈ rs, Models v r)
    {b : Branch} (sub : v ⊆ b.domain) {queue : List Relation} (within : queue ⊆ rs)
    (fuel : Nat) : v ⊆ (pump rs b queue fuel).domain := by
  induction fuel generalizing b queue with
  | zero => exact sub
  | succ k ih =>
    cases queue with
    | nil => exact sub
    | cons r rest =>
      obtain ⟨hr,hs⟩ := List.cons_subset.mp within
      rw [pump]
      split
      · exact ih sub hs
      · apply ih
        · simp only [revise]
          split
          · exact sub
          · exact preserve sub (ok r hr)
        · apply List.append_subset.mpr
          exact ⟨hs, (List.filter_sublist).subset⟩

theorem propagate_iff {v : Domain} {rs : List Relation} (ok : ∀ r ∈ rs, Models v r)
    (b : Branch) : v ⊆ (propagate rs b).domain ↔ v ⊆ b.domain := by
  refine ⟨?_, fun sub => pump_safe ok sub (List.Subset.refl _) _⟩
  suffices ∀ (k : Nat) (t : Branch) (queue : List Relation),
      v ⊆ (pump rs t queue k).domain → v ⊆ t.domain from this _ b rs
  clear ok b
  intro k b queue
  induction k generalizing b queue with
  | zero => exact id
  | succ n ih =>
    cases queue with
    | nil => exact id
    | cons r rest =>
      rw [pump]
      split
      · exact ih _ _
      · intro h
        apply List.Subset.trans (ih _ _ h)
        simp only [revise]
        split
        · exact List.Subset.refl _
        · exact List.filter_sublist.subset

structure Gain where
  cycle : String
  area : String
  here : List String
  deriving Repr, ToJson

structure Seen where
  phase : String := ""
  cycle : String := "1"
  live : List Atom := []
  gains : List Gain := []

def update (s : Seen) : List String → Seen
  | ["轮","=",n] => {s with cycle := n}
  | ["阶段","=",k] => {s with phase := k}
  | "角色"::a::"="::args =>
    let rest := s.live.filter (·.1 != a)
    match args with
    | [z,"活"] => {s with live := (a,z)::rest}
    | _ => {s with live := rest}
  | _ => s

def consume (s : Seen) (m : Msg) : Seen :=
  if m.1 != "盘面" then s else
  let rows := panelRows m.2
  let gains := if s.phase != "5" then [] else rows.filterMap fun row =>
    match row with
    | ["实物",z,"密","=",n] =>
      if Make.boards.contains z && n.toNat?.isSome then
        some (Gain.mk s.cycle z ((s.live.filter (·.2 == z)).map Prod.fst))
      else none
    | _ => none
  {rows.foldl update s with gains := s.gains ++ gains}

/-- 角色及规则限制详见 joint-proof §2。遇其他来源，完全保留对应分支。 -/
def gainsOf (q : Query) : List Gain :=
  let xs := q.target.head!.msgs
  let simple := ["大小姐","医生","护士","职员","男学生","女学生","神灵"]
  if q.header.m == "FS" && q.seed.board.all (simple.contains ·.1) &&
      !(xs.any (·.1 == "友好声明")) then (xs.foldl consume {}).gains else []

def master := "主谋"
def originVar (i : Nat) := "⑤#" ++ toString i

def network (people : List String) (gs : List Gain) : Branch × List Relation :=
  let names := gs.zipIdx
  let d := (people.map (master,·)) ++ names.flatMap fun (_,i) =>
    [(originVar i,"同区"),(originVar i,"流言")]
  let source := names.map fun (g,i) =>
    let u := originVar i
    let rows := people.flatMap fun a =>
      let possible := if g.here.contains a then ["同区","流言"] else ["流言"]
      possible.map fun v => [(master,a),(u,v)]
    Relation.mk ("轮" ++ g.cycle ++ " " ++ u ++ " " ++ g.area ++ "的可用来源") [master,u] rows
  let quota := names.flatMap fun (g,i) => names.filterMap fun (h,j) =>
    let a := originVar i
    let b := originVar j
    if i < j && h.cycle == g.cycle then
      some (Relation.mk ("轮" ++ g.cycle ++ " 流言四起至多一次") [a,b]
        [[(a,"流言"),(b,"同区")],[(a,"同区"),(b,"流言")],[(a,"同区"),(b,"同区")]])
    else none
  (⟨d,[]⟩,source ++ quota)

def inference (q : Query) : Branch :=
  let (b,rs) := network (((q.seed.board.map Prod.fst) ++ ["神灵","转校生"]).eraseDups) (gainsOf q)
  propagate rs b

def restrictSlots (q : Query) : AllowSlot :=
  if (gainsOf q).isEmpty then allowAll else
    let b := inference q
    fun y x name front _ =>
      y != "FS.R3" || x != ["FS.R6"] || front != master || b.domain.contains (master,name)

end Joint.Support
