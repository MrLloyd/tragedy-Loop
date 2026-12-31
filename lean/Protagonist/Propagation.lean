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

/-- 冻结分支含原轨迹。todo 的首项是当前原子，rows 从下一未读行开始。
    保留与待删均按出现位置逆序暂存。 -/
structure RowScan where
  old : Branch
  table : Relation
  tail : List Relation
  todo : Domain
  rows : List Domain
  kept : Domain := []
  dropped : Domain := []

namespace RowScan

def start (b : Branch) (r : Relation) (tail : List Relation) : RowScan :=
  ⟨b,r,tail,b.domain,r.rows,[],[]⟩

def accepts (d : Domain) (x : Atom) (row : Domain) :=
  row.contains x && row.all d.contains

def step (s : RowScan) : RowScan :=
  match s.todo with
  | [] => s
  | x::xs =>
    let keep := {s with todo := xs, rows := s.table.rows, kept := x::s.kept}
    if !s.table.vars.contains x.1 then keep else
    match s.rows with
    | [] => {s with todo := xs, rows := s.table.rows, dropped := x::s.dropped}
    | row::rest =>
      if accepts s.old.domain x row then keep else {s with rows := rest}

def advance (s : RowScan) : Nat → RowScan
  | 0 => s
  | n+1 => if s.todo.isEmpty then s else advance s.step n

theorem advance_add (s : RowScan) (i j : Nat) :
    (s.advance i).advance j = s.advance (i+j) := by
  induction i generalizing s with
  | zero => rw [Nat.zero_add]; rfl
  | succ i ih =>
    rw [Nat.succ_add, advance, advance]
    split
    · rename_i h
      cases j <;> simp [advance,h]
    · exact ih _

theorem frozen (s : RowScan) (n : Nat) :
    (s.advance n).old = s.old ∧ (s.advance n).table = s.table ∧
    (s.advance n).tail = s.tail := by
  induction n generalizing s with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ n ih =>
    rw [advance]
    split
    · exact ⟨rfl,rfl,rfl⟩
    · rw [(ih s.step).1,(ih s.step).2.1,(ih s.step).2.2]
      unfold step
      split <;> repeat' first | exact ⟨rfl,rfl,rfl⟩ | split

/-- 每个原子至多查遍全表，再用一步结清空后缀。 -/
def left (s : RowScan) :=
  match s.todo with
  | [] => 0
  | _::xs => xs.length * (s.table.rows.length + 1) + s.rows.length + 1

theorem progress (s : RowScan) (h : s.todo.isEmpty = false) : s.step.left < s.left := by
  cases s with
  | mk b r q todo rows k d =>
    cases todo with
    | nil => contradiction
    | cons x xs =>
      cases xs <;> cases rows <;>
        simp only [step] <;>
        (repeat' split) <;> simp only [left,List.length_cons,List.length_nil,Nat.succ_mul,Nat.zero_mul] <;> omega

theorem complete (s : RowScan) (n : Nat) (h : s.left ≤ n) :
    (s.advance n).todo = [] := by
  induction n generalizing s with
  | zero =>
    rw [advance]
    unfold left at h
    split at h
    · assumption
    · omega
  | succ n ih =>
    rw [advance]
    split
    · simpa using (show s.todo.isEmpty = true from by assumption)
    · rename_i ne
      have lt := s.progress (Bool.eq_false_iff.mpr ne)
      exact ih _ (by omega)

def has (b : Branch) (r : Relation) (rows : List Domain) (x : Atom) :=
  !r.vars.contains x.1 || rows.any (accepts b.domain x)

/-- 用未扫后缀解释断点。want 为真取保留列，为假取待删列。 -/
def decode (s : RowScan) (want : Bool) : Domain :=
  (if want then s.kept else s.dropped).reverse ++
  match s.todo with
  | [] => []
  | x::xs =>
    let rest := xs.filter fun y => has s.old s.table s.table.rows y == want
    if has s.old s.table s.rows x == want then x::rest else rest

theorem step_decode (s : RowScan) (want : Bool) : s.step.decode want = s.decode want := by
  cases s with
  | mk b r q todo rows k d =>
    cases todo with
    | nil => rfl
    | cons x xs =>
      cases rows <;> simp only [step] <;> (repeat' split) <;>
        cases xs <;>
        cases want <;> simp_all [decode,has,List.any_cons,List.append_assoc,List.filter_cons]

theorem advance_decode (s : RowScan) (n : Nat) (want : Bool) :
    (s.advance n).decode want = s.decode want := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [advance]
    split
    · rfl
    · rw [ih,step_decode]

theorem scan_eq (b : Branch) (r : Relation) (q : List Relation) (n : Nat)
    (h : (start b r q).left ≤ n) :
    let t := (start b r q).advance n
    t.kept.reverse = r.revise b.domain ∧
    t.dropped.reverse = b.domain.filter (fun x => !(has b r r.rows x)) := by
  have eq (w : Bool) := advance_decode (start b r q) n w
  have done := complete _ n h
  have init (w : Bool) : (start b r q).decode w =
      b.domain.filter (fun x => has b r r.rows x == w) := by
    simp only [decode,start,List.reverse_nil,List.nil_append]
    cases b.domain <;> simp [List.filter_cons]
  constructor
  · have e := eq true
    rw [init,decode,done] at e
    simp only [↓reduceIte,List.append_nil] at e
    rw [e]
    apply List.filter_congr
    intro x _
    apply Bool.eq_iff_iff.mpr
    simp only [Relation.revise,Relation.support,has,Bool.or_eq_true,List.find?_isSome,List.any_eq_true,beq_iff_eq]
    rfl
  · have e := eq false
    rw [init,decode,done] at e
    simpa using e

def commit (s : RowScan) : Branch :=
  if s.todo.isEmpty then
    let d := s.kept.reverse
    if d.length == s.old.domain.length then s.old else
      ⟨d,⟨s.table.reason,s.dropped.reverse⟩ :: s.old.trail⟩
  else s.old

theorem uncommitted (s : RowScan) (n : Nat) (h : (s.advance n).todo ≠ []) :
    (s.advance n).commit = s.old := by
  simp [commit,h,(frozen s n).1]

def finish (s : RowScan) := (s.advance s.left).commit

theorem start_limit (b : Branch) (r : Relation) (q : List Relation) :
    (start b r q).left = b.domain.length * (r.rows.length + 1) := by
  simp only [left,start]
  cases b.domain <;> simp [Nat.succ_mul,Nat.add_assoc]

theorem finish_resume (s : RowScan) (i : Nat) : (s.advance i).finish = s.finish := by
  have stable (t : RowScan) (j : Nat) (h : t.todo = []) : t.advance j = t := by
    cases j <;> simp [advance,h]
  unfold finish
  congr 1
  let j := (s.advance i).left
  calc
    _ = ((s.advance i).advance j).advance s.left :=
      (stable _ _ (complete _ j (Nat.le_refl _))).symm
    _ = (s.advance s.left).advance (i+j) := by
      rw [advance_add,advance_add,advance_add,← Nat.add_assoc,Nat.add_comm (i+j)]
    _ = _ := stable _ _ (complete _ _ (Nat.le_refl _))

end RowScan

def revise (b : Branch) (r : Relation) (tail : List Relation := []) : Branch :=
  (RowScan.start b r tail).finish

theorem RowScan.finish_eq (b : Branch) (r : Relation) (q : List Relation) :
    (start b r q).finish =
    let d := r.revise b.domain
    if d.length == b.domain.length then b else
      ⟨d,⟨r.reason,b.domain.filter (fun x => !d.contains x)⟩ :: b.trail⟩ := by
  let s := start b r q
  have h := scan_eq b r q s.left (Nat.le_refl _)
  have drop : b.domain.filter (fun x => !(has b r r.rows x)) =
      b.domain.filter (fun x => !(r.revise b.domain).contains x) := by
    apply List.filter_congr
    intro x hx
    have eq : (r.revise b.domain).contains x = has b r r.rows x := by
      apply Bool.eq_iff_iff.mpr
      simp only [List.contains_iff,List.mem_filter,hx,true_and,Relation.revise,
        Relation.support,has,Bool.or_eq_true,List.find?_isSome,List.any_eq_true,beq_iff_eq]
      rfl
    rw [eq]
  change (s.advance s.left).commit = _
  have fr := frozen s s.left
  simp only [commit,complete s s.left (Nat.le_refl _),List.isEmpty_nil,↓reduceIte,
    fr.1,fr.2.1, show (s.advance s.left).kept.reverse = _ from h.1,
    show (s.advance s.left).dropped.reverse = _ from h.2,drop]
  rfl

theorem RowScan.to_revise (b : Branch) (r : Relation) (q : List Relation) :
    revise b r q = revise b r := by
  simp only [revise,finish_eq]

/-- 按变量建立倒排。失效后只把受影响的关系重新入队。 -/
def dependents (rs : List Relation) (vars : List String) : List Relation :=
  rs.filter fun r => r.vars.any vars.contains

/-- 整表间断点。表内断点另由 RowScan 保存，恢复须沿用本轮固定表。 -/
@[ext] structure Pending where
  branch : Branch
  queue : List Relation

def pump (rs : List Relation) (b : Branch) (queue : List Relation) : Nat → Pending
  | 0 => ⟨b,queue⟩
  | fuel+1 => match queue with
    | [] => ⟨b,[]⟩
    | r::tail =>
      let c := revise b r tail
      if c.domain.length == b.domain.length then pump rs b tail fuel
      else pump rs c (tail ++ dependents rs (c.trail.head?.toList.flatMap fun e => e.removed.map Prod.fst)) fuel

theorem pump_rows (rs : List Relation) (b : Branch) (r : Relation)
    (tail : List Relation) (fuel i : Nat) :
    pump rs b (r::tail) (fuel+1) =
      let s := (RowScan.start b r tail).advance i
      let c := s.finish
      if c.domain.length == s.old.domain.length then pump rs s.old s.tail fuel
      else pump rs c (s.tail ++ dependents rs
        (c.trail.head?.toList.flatMap fun e => e.removed.map Prod.fst)) fuel := by
  have h := RowScan.frozen (RowScan.start b r tail) i
  simp only [pump,RowScan.finish_resume,h.1,h.2.2]
  rfl

/-- 以原分支递推方程刻画投影，无需保留第二个执行函数。 -/
theorem pump_projection (rs : List Relation) (f : Branch → List Relation → Nat → Branch)
    (zero : ∀ b q, f b q 0 = b)
    (empty : ∀ b k, f b [] (k+1) = b)
    (step : ∀ b r tail k, f b (r::tail) (k+1) =
      let c := revise b r
      if c.domain.length == b.domain.length then f b tail k
      else f c (tail ++ dependents rs
        (c.trail.head?.toList.flatMap fun e => e.removed.map Prod.fst)) k)
    (b : Branch) (q : List Relation) (fuel : Nat) :
    (pump rs b q fuel).branch = f b q fuel := by
  induction fuel generalizing b q with
  | zero => exact (zero b q).symm
  | succ k ih =>
    cases q with
    | nil => exact (empty b k).symm
    | cons r tail =>
      simp only [pump, RowScan.to_revise, step]
      split <;> apply ih

def resume (rs : List Relation) (p : Pending) (fuel : Nat) :=
  pump rs p.branch p.queue fuel

theorem pump_add (rs : List Relation) (b : Branch) (q : List Relation) (i j : Nat) :
    resume rs (pump rs b q i) j = pump rs b q (i + j) := by
  induction i generalizing b q with
  | zero => rw [Nat.zero_add]; rfl
  | succ i ih =>
    rw [Nat.succ_add]
    cases q with
    | nil => cases j <;> rfl
    | cons r tail =>
      simp only [pump, RowScan.to_revise]
      split <;> apply ih

/-- 每次出队支付一单位，严格收缩释放至多一整轮的额度。 -/
theorem pump_empty (rs : List Relation) (b : Branch) (q : List Relation) (fuel : Nat)
    (enough : q.length + b.domain.length * rs.length ≤ fuel) :
    (pump rs b q fuel).queue = [] := by
  induction fuel generalizing b q with
  | zero =>
    have h : q.length = 0 := by omega
    exact List.length_eq_zero_iff.mp h
  | succ k ih =>
    cases q with
    | nil => rfl
    | cons r tail =>
      simp only [List.length_cons] at enough
      rw [pump, RowScan.to_revise]
      split
      · apply ih; omega
      · rename_i changed
        have lt : (revise b r).domain.length < b.domain.length := by
          have le : (revise b r).domain.length ≤ b.domain.length := by
            simp only [revise, RowScan.finish_eq]
            split
            · exact Nat.le_refl _
            · exact List.length_filter_le _ _
          simp only [beq_iff_eq] at changed
          omega
        have bound := Nat.mul_le_mul_right rs.length lt
        rw [Nat.succ_mul] at bound
        apply ih
        rw [List.length_append]
        have wake (vs : List String) : (dependents rs vs).length ≤ rs.length :=
          List.length_filter_le _ _
        apply Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left (wake _) _) _)
        omega

def budget (rs : List Relation) (b : Branch) := (b.domain.length + 1) * rs.length

def propagate (rs : List Relation) (b : Branch) :=
  (pump rs b rs (budget rs b)).branch

theorem propagate_complete (rs : List Relation) (b : Branch) (i j : Nat)
    (h : i + j = budget rs b) :
    resume rs (pump rs b rs i) j = ⟨propagate rs b, []⟩ := by
  rw [pump_add, h]
  have drained := pump_empty rs b rs (budget rs b) (by
    unfold budget
    simp [Nat.succ_mul, Nat.add_comm])
  unfold propagate
  exact Pending.ext_iff.mpr ⟨rfl, drained⟩

theorem pump_safe {v : Domain} {rs : List Relation} (ok : ∀ r ∈ rs, Models v r)
    {b : Branch} (sub : v ⊆ b.domain) {queue : List Relation} (within : queue ⊆ rs)
    (fuel : Nat) : v ⊆ (pump rs b queue fuel).branch.domain := by
  induction fuel generalizing b queue with
  | zero => exact sub
  | succ k ih =>
    cases queue with
    | nil => exact sub
    | cons r rest =>
      obtain ⟨hr,hs⟩ := List.cons_subset.mp within
      rw [pump, RowScan.to_revise]
      split
      · exact ih sub hs
      · apply ih
        · simp only [revise, RowScan.finish_eq]
          split
          · exact sub
          · exact preserve sub (ok r hr)
        · apply List.append_subset.mpr
          exact ⟨hs, (List.filter_sublist).subset⟩

theorem propagate_iff {v : Domain} {rs : List Relation} (ok : ∀ r ∈ rs, Models v r)
    (b : Branch) : v ⊆ (propagate rs b).domain ↔ v ⊆ b.domain := by
  refine ⟨?_, fun sub => pump_safe ok sub (List.Subset.refl _) _⟩
  suffices ∀ (k : Nat) (t : Branch) (queue : List Relation),
      v ⊆ (pump rs t queue k).branch.domain → v ⊆ t.domain from this _ b rs
  clear ok b
  intro k b queue
  induction k generalizing b queue with
  | zero => exact id
  | succ n ih =>
    cases queue with
    | nil => exact id
    | cons r rest =>
      rw [pump, RowScan.to_revise]
      split
      · exact ih _ _
      · intro h
        apply List.Subset.trans (ih _ _ h)
        simp only [revise, RowScan.finish_eq]
        split
        · exact List.Subset.refl _
        · exact List.filter_sublist.subset

/-- 所有行读取的坐标都登记在本表。 -/
def Scoped (r : Relation) : Prop :=
  ∀ row ∈ r.rows, ∀ x ∈ row, x.1 ∈ r.vars

private theorem supported {r : Relation} {d : Domain} (h : r.revise d = d) :
    Models d r := by
  intro x hx hv
  have mem : x ∈ r.revise d := h.symm ▸ hx
  have test := (List.mem_filter.mp mem).2
  simp [hv, Relation.support, List.find?_isSome, List.any_eq_true, List.all_eq_true] at test
  obtain ⟨row,hm,hi,sub⟩ := test
  exact ⟨row,hm,hi,fun {_} h => sub _ _ h⟩

/-- 只有队内表可能暂失支持。 -/
theorem pending_models (rs : List Relation) (sc : ∀ r ∈ rs, Scoped r)
    (b : Branch) (q : List Relation) (fuel : Nat)
    (inv : ∀ r ∈ rs, r ∉ q → Models b.domain r) :
    ∀ r ∈ rs, r ∉ (pump rs b q fuel).queue → Models (pump rs b q fuel).branch.domain r := by
  induction fuel generalizing b q with
  | zero => exact inv
  | succ k ih =>
    cases q with
    | nil => exact inv
    | cons s tail =>
      simp only [pump, revise, RowScan.finish_eq]
      split
      · rename_i same
        simp only [beq_self_eq_true, ↓reduceIte]
        apply ih
        intro r hr absent
        by_cases eq : r = s
        · subst r
          apply supported
          exact List.Sublist.eq_of_length (List.filter_sublist) (beq_iff_eq.mp same)
        · exact inv r hr (by simp [eq, absent])
      · rename_i diff
        simp only [diff, ↓reduceIte]
        apply ih
        intro r hr absent
        simp [dependents, hr, List.any_eq_true] at absent
        have old : Models b.domain r := by
          apply inv r hr
          simp only [List.mem_cons, not_or]
          refine ⟨?_, absent.1⟩
          intro eq
          subst r
          apply diff
          have same : s.revise b.domain = b.domain := by
            unfold Relation.revise
            apply List.filter_eq_self.mpr
            intro x hx
            by_cases hv : x.1 ∈ s.vars
            · exact (List.mem_filter.mp (absent.2 x.1 hv x.2 hx)).2
            · simp [hv]
          simp [same]
        intro x hx hv
        obtain ⟨row, hm, incl, sub⟩ := old x (List.mem_filter.mp hx).1 hv
        refine ⟨row, hm, incl, ?_⟩
        intro y hy
        exact absent.2 y.1 (sc r hr row hm y hy) y.2 (sub hy)

theorem propagate_stable (rs : List Relation) (sc : ∀ r ∈ rs, Scoped r) (b : Branch) :
    ∀ r ∈ rs, Models (propagate rs b).domain r := by
  intro r hr
  apply pending_models rs sc b rs (budget rs b) (fun _ h n => (n h).elim) r hr
  rw [pump_empty rs b rs _ (by unfold budget; simp [Nat.succ_mul, Nat.add_comm])]
  simp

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

namespace BuildScan

abbrev Cell := String × Bool

/-- 仅冻结坐标顺序，不求值。低位每两格进一，高位按位置计。 -/
structure PlanOf (ι : Type) where
  reason : String
  vars : List String
  cells : List ι
  read : ι → Option Domain
  rejection : String

abbrev Plan := PlanOf Cell

def source (people : List String) (p : Gain × Nat) : Plan :=
  let u := originVar p.2
  ⟨"轮" ++ p.1.cycle ++ " " ++ u ++ " " ++ p.1.area ++ "的可用来源", [master,u],
    people.flatMap (fun a => [(a,false),(a,true)]),
    fun (a,k) => if k then some [(master,a),(u,"流言")]
      else if p.1.here.contains a then some [(master,a),(u,"同区")] else none,
    "不在同区名单"⟩

def quota (p q : Gain × Nat) : Option Plan :=
  let a := originVar p.2
  let b := originVar q.2
  if p.2 < q.2 && q.1.cycle == p.1.cycle then
    some ⟨"轮" ++ p.1.cycle ++ " 流言四起至多一次", [a,b],
      [("流言",false),("流言",true),("同区",false),("同区",true)],
      fun (v,k) => if v == "流言" && k then none else
        some [(a,v),(b,if v == "流言" || k then "同区" else "流言")],
      "同轮双流言"⟩
  else none

def plans (people : List String) (gs : List Gain) :=
  let ns := gs.zipIdx
  ns.map (source people) ++ ns.flatMap fun p => ns.filterMap (quota p)

structure StateOf (ι : Type) where
  layer : Nat
  original : Branch
  fixed : List (PlanOf ι)
  todo : List (PlanOf ι)
  built : List Relation := []
  seen : List Domain := []
  offset : Nat := 0
  rejected : List (Nat × Nat × String) := []

abbrev State := StateOf Cell

variable {ι : Type}

def start (layer : Nat) (b : Branch) (ps : List (PlanOf ι)) : StateOf ι :=
  ⟨layer,b,ps,ps,[],[],0,[]⟩

def cursor (s : State) := (s.built.length, s.offset / 2, s.offset % 2)

def step (s : StateOf ι) : StateOf ι :=
  match s.todo with
  | [] => s
  | p :: ps =>
    match p.cells with
    | [] => {s with todo := ps, offset := 0, seen := [], built := ⟨p.reason,p.vars,s.seen.reverse⟩ :: s.built}
    | c :: cs =>
      let t := {s with todo := {p with cells := cs} :: ps, offset := s.offset + 1}
      match p.read c with
      | none => {t with rejected := (s.built.length,s.offset,p.rejection) :: s.rejected}
      | some row => {t with seen := row :: s.seen}

def advance : Nat → StateOf ι → StateOf ι
  | 0, s => s
  | n+1, s => advance n (step s)

theorem advance_add (m n : Nat) (s : StateOf ι) :
    advance n (advance m s) = advance (m+n) s := by
  induction m generalizing s with
  | zero => simp [advance]
  | succ m ih => rw [Nat.succ_add, advance, advance, ih]

def cost : List (PlanOf ι) → Nat
  | [] => 0
  | p :: ps => p.cells.length + 1 + cost ps

theorem progress (s : StateOf ι) (h : s.todo ≠ []) :
    cost (step s).todo + 1 = cost s.todo := by
  unfold step
  split
  · contradiction
  · rename_i p ps e
    split
    · rename_i f
      simp [e,f,cost,Nat.add_comm]
    · rename_i c cs f
      dsimp only
      split <;> simp [e,f,cost] <;> omega

theorem complete (n : Nat) (s : StateOf ι) (h : cost s.todo ≤ n) :
    (advance n s).todo = [] := by
  induction n generalizing s with
  | zero =>
    simp only [advance]
    cases e : s.todo <;> simp [e,cost] at h ⊢ <;> omega
  | succ n ih =>
    apply ih (step s)
    cases e : s.todo
    · simp [step,e,cost]
    · have := progress s (by simp [e])
      omega

/-- 仅供证明的后缀解释。 -/
def full (p : PlanOf ι) : Relation := ⟨p.reason,p.vars,p.cells.filterMap p.read⟩

def decode (s : StateOf ι) : List Relation :=
  s.built.reverse ++ match s.todo with
  | [] => []
  | p :: ps => ⟨p.reason,p.vars,s.seen.reverse ++ (full p).rows⟩ :: ps.map full

theorem invariant (s : StateOf ι) :
    (step s).layer = s.layer ∧ (step s).original = s.original ∧
    (step s).fixed = s.fixed ∧ decode (step s) = decode s := by
  unfold step
  split
  · exact ⟨rfl,rfl,rfl,rfl⟩
  · rename_i p ps e
    split
    · rename_i f
      simp [decode,e,f,full]
      cases ps <;> simp [full]
    · rename_i c cs f
      dsimp only
      split <;> rename_i g <;> simp [decode,e,f,full,g]

theorem saved (n : Nat) (s : StateOf ι) :
    (advance n s).layer = s.layer ∧ (advance n s).original = s.original ∧
    (advance n s).fixed = s.fixed ∧ decode (advance n s) = decode s := by
  induction n generalizing s with
  | zero => exact ⟨rfl,rfl,rfl,rfl⟩
  | succ n ih =>
    obtain ⟨a,b,c,d⟩ := ih (step s)
    obtain ⟨w,x,y,z⟩ := invariant s
    exact ⟨a.trans w,b.trans x,c.trans y,d.trans z⟩

def finish (s : StateOf ι) : Branch × List Relation :=
  let t := advance (cost s.todo) s
  (t.original,t.built.reverse)

theorem finish_eq (s : StateOf ι) : finish s = (s.original,decode s) := by
  obtain ⟨_,b,_,d⟩ := saved (cost s.todo) s
  dsimp only [finish]
  rw [b, ← d]
  simp [decode,complete _ s (Nat.le_refl _)]

theorem resume (n : Nat) (s : StateOf ι) : finish (advance n s) = finish s := by
  rw [finish_eq,finish_eq,(saved n s).2.1,(saved n s).2.2.2]

theorem generate (l : Nat) (b : Branch) (ps : List (PlanOf ι)) :
    finish (start l b ps) = (b,ps.map full) := by
  rw [finish_eq]
  cases ps <;> simp [start,decode,full]

end BuildScan

/-- 原式仅供等式核对，执行入口只走扫描器。 -/
def networkFormula (people : List String) (gs : List Gain) : Branch × List Relation :=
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

open BuildScan in
def networkStart (people : List String) (gs : List Gain) : State :=
  let d := people.map (master,·) ++ gs.zipIdx.flatMap fun (_,i) =>
    [(originVar i,"同区"),(originVar i,"流言")]
  start 0 ⟨d,[]⟩ (plans people gs)

def network (people : List String) (gs : List Gain) : Branch × List Relation :=
  BuildScan.finish (networkStart people gs)

theorem network_resume (people : List String) (gs : List Gain) (n : Nat) :
    BuildScan.finish (BuildScan.advance n (networkStart people gs)) = network people gs :=
  BuildScan.resume _ _

namespace BuildScan

theorem source_eq (people : List String) (g : Gain) (i : Nat) :
    full (source people (g,i)) =
      Relation.mk ("轮" ++ g.cycle ++ " " ++ originVar i ++ " " ++ g.area ++ "的可用来源")
        [master,originVar i] (people.flatMap fun a =>
          (if g.here.contains a then ["同区","流言"] else ["流言"]).map fun v =>
            [(master,a),(originVar i,v)]) := by
  simp only [full,source,Relation.mk.injEq,true_and]
  induction people with
  | nil => rfl
  | cons a as ih =>
    simp only [List.flatMap_cons,List.filterMap_append,ih]
    cases h : g.here.contains a <;> simp only [List.filterMap_cons,h,Bool.false_eq_true,
      if_true,if_false,List.filterMap_nil] <;> rfl

theorem quota_eq (g h : Gain) (i j : Nat) :
    (quota (g,i) (h,j)).map full =
    if i < j && h.cycle == g.cycle then
      some (Relation.mk ("轮" ++ g.cycle ++ " 流言四起至多一次") [originVar i,originVar j]
        [[(originVar i,"流言"),(originVar j,"同区")],[(originVar i,"同区"),(originVar j,"流言")],
          [(originVar i,"同区"),(originVar j,"同区")]])
    else none := by
  unfold quota
  dsimp only
  split <;> rfl

end BuildScan

open BuildScan in
theorem network_eq (people : List String) (gs : List Gain) :
    network people gs = networkFormula people gs := by
  unfold network networkStart
  dsimp only
  rw [BuildScan.generate]
  simp only [plans,networkFormula,List.map_append,List.map_map,
    List.map_flatMap,List.map_filterMap,Function.comp_def]
  congr 2
  · apply congrArg (fun f => gs.zipIdx.map f)
    funext ⟨g,i⟩
    exact source_eq people g i
  · apply congrArg (fun f => gs.zipIdx.flatMap f)
    funext ⟨g,i⟩
    apply congrArg (fun f => gs.zipIdx.filterMap f)
    funext ⟨h,j⟩
    exact quota_eq g h i j

theorem network_scoped (people : List String) (gs : List Gain) :
    ∀ r ∈ (network people gs).2, Scoped r := by
  intro r hr
  rw [network_eq] at hr
  simp only [networkFormula, List.mem_append, List.mem_map, List.mem_flatMap,
    List.mem_filterMap] at hr
  rcases hr with ⟨⟨g,i⟩, _, rfl⟩ | ⟨⟨g,i⟩, _, ⟨h,j⟩, _, eq⟩
  · intro row hm x hx
    simp only [List.mem_flatMap, List.mem_map] at hm
    obtain ⟨a, _, u, _, rfl⟩ := hm
    simp at hx
    rcases hx with rfl | rfl <;> simp
  · dsimp only at eq
    split at eq <;> simp at eq
    subst r
    intro row hm x hx
    simp at hm
    rcases hm with rfl | rfl | rfl <;> simp at hx <;> rcases hx with rfl | rfl <;> simp

def inference (q : Query) : Branch :=
  let (b,rs) := network (((q.seed.board.map Prod.fst) ++ ["神灵","转校生"]).eraseDups) (gainsOf q)
  propagate rs b

theorem inference_stable (q : Query) :
    let rs := (network (((q.seed.board.map Prod.fst) ++ ["神灵","转校生"]).eraseDups)
      (gainsOf q)).2
    ∀ r ∈ rs, Models (inference q).domain r :=
  propagate_stable _ (network_scoped _ _) _

def restrictSlots (q : Query) : AllowSlot :=
  if (gainsOf q).isEmpty then allowAll else
    let b := inference q
    fun y x name front _ =>
      y != "FS.R3" || x != ["FS.R6"] || front != master || b.domain.contains (master,name)

theorem inference_eq (q : Query) :
    inference q =
      let (b,rs) := networkFormula (((q.seed.board.map Prod.fst) ++ ["神灵","转校生"]).eraseDups)
        (gainsOf q)
      propagate rs b := by
  unfold inference
  rw [network_eq]

theorem restrictSlots_eq (q : Query) :
    restrictSlots q =
      if (gainsOf q).isEmpty then allowAll else
        let (b,rs) := networkFormula (((q.seed.board.map Prod.fst) ++ ["神灵","转校生"]).eraseDups)
          (gainsOf q)
        fun y x name front _ =>
          y != "FS.R3" || x != ["FS.R6"] || front != master ||
            (propagate rs b).domain.contains (master,name) := by
  unfold restrictSlots
  rw [inference_eq]

end Joint.Support
