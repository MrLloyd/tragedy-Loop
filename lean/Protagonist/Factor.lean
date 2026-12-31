import Protagonist.Propagation

/-! 逐轴编址的局部表。坐标值使用层内字典的键，停用及未知均为独立键。
    构造、修订与回唤均走 Support。没有跨分支可变缓存。 -/
namespace Joint.Support
open BuildScan

abbrev Axis := String × List String

def atoms (a : Axis) : Domain := a.2.map (a.1, ·)

def grid (axes : List Axis) : Family Domain :=
  Family.seq (axes.map (fun a => Family.ofList (atoms a)))

def Box : List Axis → Domain → Prop
  | [], row => row = []
  | a :: tail, row => ∃ x ∈ atoms a, ∃ xs, Box tail xs ∧ row = x :: xs

theorem grid_exact (axes : List Axis) (row : Domain) :
    (grid axes).describes row ↔ Box axes row := by
  induction axes generalizing row with
  | nil => simp [grid,Family.seq,Family.ofList,Box]
  | cons a tail ih =>
    simp [grid] at ih
    simp only [grid,List.map_cons,Family.seq,Family.prod,Family.weave,Family.map,
      Family.ofList,Box]
    constructor
    · rintro ⟨_,⟨x,hx,ys,hy,rfl⟩,rfl⟩
      exact ⟨x,hx,ys,(ih ys).mp hy,rfl⟩
    · rintro ⟨x,hx,ys,hy,rfl⟩
      exact ⟨_,⟨x,hx,ys,(ih ys).mpr hy,rfl⟩,rfl⟩

theorem box_shape {axes : List Axis} {row : Domain} (h : Box axes row) :
    row.map Prod.fst = axes.map Prod.fst ∧ row ⊆ axes.flatMap atoms := by
  induction axes generalizing row with
  | nil => simp [Box] at h; subst row; simp
  | cons a tail ih =>
    obtain ⟨x,hx,xs,hs,rfl⟩ := h
    obtain ⟨eq,sub⟩ := ih hs
    constructor
    · obtain ⟨v,_,rfl⟩ := List.mem_map.mp hx
      simp [eq]
    · exact List.cons_subset.mpr ⟨List.mem_append_left _ hx,
        List.Subset.trans sub (List.subset_append_right _ _)⟩

structure Factor where
  reason : String
  axes : List Axis
  accept : Domain → Bool
  distinct : (axes.map Prod.fst).Nodup

namespace Factor

def plan (f : Factor) : PlanOf Nat :=
  let g := grid f.axes
  ⟨f.reason, f.axes.map Prod.fst, List.range g.size,
    fun i => (g.get i).filter f.accept, f.reason⟩

def table (f : Factor) := full f.plan

theorem row_iff (f : Factor) (row : Domain) :
    row ∈ f.table.rows ↔ Box f.axes row ∧ f.accept row = true := by
  simp only [table,full,plan,List.mem_filterMap,List.mem_range,
    ← grid_exact,Family.exact]
  constructor
  · rintro ⟨i,hi,h⟩
    cases e : (grid f.axes).get i <;> simp [e, Option.filter] at h
    obtain ⟨yes,rfl⟩ := h
    exact ⟨⟨_,hi,e⟩,yes⟩
  · rintro ⟨⟨i,hi,h⟩,yes⟩
    exact ⟨i,hi,by simp [h,yes]⟩

theorem scope_ok (f : Factor) : Scoped f.table := by
  intro row hr x hx
  change x.1 ∈ f.axes.map Prod.fst
  rw [← (box_shape ((f.row_iff row).mp hr).1).1]
  exact List.mem_map_of_mem hx

theorem unique (f : Factor) (row : Domain) (h : row ∈ f.table.rows) :
    (row.map Prod.fst).Nodup := by
  rw [(box_shape ((f.row_iff row).mp h).1).1]
  exact f.distinct

/-- 常量真值也占一轴，假式在该轴上产生空表。 -/
def guard (name sentinel : String) (test : Bool) : Factor :=
  ⟨name,[(sentinel,["1"])],fun _ => test,by simp⟩

def unary (reason : String) (a : Axis) (ok : String → Bool) : Factor :=
  ⟨reason,[a],fun row => match row with | [(_,v)] => ok v | _ => false,by simp⟩

def binary (reason : String) (a b : Axis) (ne : a.1 ≠ b.1)
    (ok : String → String → Bool) : Factor :=
  ⟨reason,[a,b],fun row => match row with
    | [(_,x),(_,y)] => ok x y
    | _ => false,by simp [ne]⟩

theorem unary_iff (reason : String) (a : Axis) (ok : String → Bool) (x : String) :
    [(a.1,x)] ∈ (unary reason a ok).table.rows ↔ x ∈ a.2 ∧ ok x = true := by
  rw [row_iff]
  simp [Box,unary,atoms]

theorem binary_iff (reason : String) (a b : Axis) (ne : a.1 ≠ b.1)
    (ok : String → String → Bool) (x y : String) :
    [(a.1,x),(b.1,y)] ∈ (binary reason a b ne ok).table.rows ↔
      x ∈ a.2 ∧ y ∈ b.2 ∧ ok x y = true := by
  rw [row_iff]
  simp [Box,binary,atoms,and_assoc]

end Factor

namespace Network

def seed (axes : List Axis) : Branch := ⟨axes.flatMap atoms,[]⟩

def build (layer : Nat) (b : Branch) (fs : List Factor) :=
  start layer b (fs.map Factor.plan)

def run (s : StateOf Nat) :=
  let (b,rs) := finish s
  propagate rs b

theorem resume (s : StateOf Nat) (n : Nat) : run (advance n s) = run s := by
  simp only [run, BuildScan.resume]

theorem built (layer : Nat) (b : Branch) (fs : List Factor) :
    finish (build layer b fs) = (b,fs.map Factor.table) := by
  simp [build,BuildScan.generate,List.map_map,Function.comp_def,Factor.table]

theorem run_eq (layer : Nat) (b : Branch) (fs : List Factor) :
    run (build layer b fs) = propagate (fs.map Factor.table) b := by
  simp only [run,built]

theorem stable (layer : Nat) (b : Branch) (fs : List Factor) (f : Factor) (mem : f ∈ fs) :
    Models (run (build layer b fs)).domain f.table := by
  rw [run_eq]
  apply propagate_stable _ _ _ _ (List.mem_map_of_mem mem)
  rintro _ h
  obtain ⟨g,_,rfl⟩ := List.mem_map.mp h
  exact g.scope_ok

def Satisfies (v : Domain) (fs : List Factor) : Prop :=
  ∀ f ∈ fs, ∃ row ∈ f.table.rows, row ⊆ v

def Single (v : Domain) : Prop :=
  ∀ x ∈ v, ∀ y ∈ v, x.1 = y.1 → x = y

theorem model {v : Domain} {fs : List Factor} (one : Single v) (ok : Satisfies v fs) :
    ∀ r ∈ fs.map Factor.table, Models v r := by
  intro r hr x hx hv
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hr
  obtain ⟨row,hr,sub⟩ := ok f hf
  have keys := (box_shape ((f.row_iff row).mp hr).1).1
  change x.1 ∈ f.axes.map Prod.fst at hv
  rw [← keys] at hv
  obtain ⟨y,hy,e⟩ := List.mem_map.mp hv
  exact ⟨row,hr,(one y (sub hy) x hx e) ▸ hy,sub⟩

theorem survives {v : Domain} {fs : List Factor} (one : Single v) (ok : Satisfies v fs)
    (layer : Nat) (b : Branch) :
    v ⊆ (run (build layer b fs)).domain ↔ v ⊆ b.domain := by
  rw [run_eq]
  exact propagate_iff (model one ok) b

/-- 只追加必要表时保留已删值的反证。扩行、重定向或换层另从 seed 建造。 -/
def strengthen (layer : Nat) (b : Branch) (fs more : List Factor) (extra : Domain) :=
  let prev := run (build layer b fs)
  run (build layer {prev with domain := prev.domain ++ extra} (fs ++ more))

theorem strengthen_safe {v : Domain} {fs more : List Factor} (one : Single v)
    (ok : Satisfies v (fs ++ more)) (layer : Nat) (b : Branch) (extra : Domain)
    (sub : v ⊆ b.domain ++ extra)
    (fresh : ∀ x ∈ extra, ∀ f ∈ fs, x.1 ∉ f.table.vars) :
    v ⊆ (strengthen layer b fs more extra).domain := by
  unfold strengthen
  dsimp only
  rw [survives one ok]
  let u := v.filter b.domain.contains
  have small : u ⊆ b.domain := fun _ hx => List.contains_iff.mp (List.mem_filter.mp hx).2
  have old : Satisfies u fs := by
    intro f hf
    obtain ⟨row,hr,rsub⟩ := ok f (List.mem_append_left _ hf)
    refine ⟨row,hr,?_⟩
    intro x hx
    refine List.mem_filter.mpr ⟨rsub hx,List.contains_iff.mpr ?_⟩
    rcases List.mem_append.mp (sub (rsub hx)) with h|h
    · exact h
    · exact (fresh x h f hf (f.scope_ok row hr x hx)).elim
  have single : Single u := fun x hx y hy => one x (List.mem_filter.mp hx).1 y (List.mem_filter.mp hy).1
  have kept := (survives single old layer b).mpr small
  intro x hx
  rcases List.mem_append.mp (sub hx) with h|h
  · exact List.mem_append_left _ (kept (List.mem_filter.mpr ⟨hx,List.contains_iff.mpr h⟩))
  · exact List.mem_append_right _ h

end Network
end Joint.Support
