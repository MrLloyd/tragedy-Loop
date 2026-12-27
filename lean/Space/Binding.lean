import Space.Domain
namespace Rule.Space

variable {α σ : Type} [DecidableEq α] [DecidableEq σ]

namespace Domain

/-- 域为空时的处理由规则表达指定。显式放弃与合法空元组保留不同标签。 -/
inductive Entry where
  | required | optional | elective
  deriving DecidableEq, Repr

inductive Offer (α : Type) where
  | absent
  | emptyStep
  | request (skip : Bool) (choices : Domain α)
  deriving DecidableEq, Repr

def openAt (d : Domain α) (policy : Entry) : Offer α :=
  match policy with
  | .elective => .request true d
  | .optional => if (d.nth? 0).isSome then .request false d else .absent
  | .required => if (d.nth? 0).isSome then .request false d else .emptyStep

theorem empty_modes (d : Domain α) (h : ¬ ∃ v, d.accepts v) :
    d.openAt .required = .emptyStep ∧ d.openAt .optional = .absent ∧
    d.openAt .elective = .request true d := by
  have empty := (d.nth_none_iff 0).mpr (Nat.le_of_not_gt (fun p => h (d.nonempty_iff.mpr p)))
  simp [openAt,empty]

theorem request_nonempty (d : Domain α) {v : List α} (h : d.accepts v) :
    d.openAt .required = .request false d ∧ d.openAt .optional = .request false d := by
  have pos := d.nonempty_iff.mp ⟨v,h⟩
  have some : (d.nth? 0).isSome := by
    cases e : d.nth? 0 with
    | none => exact False.elim ((Nat.not_le_of_gt pos) ((d.nth_none_iff 0).mp e))
    | some _ => rfl
  simp [openAt,some]

/-- 把分支号作为行首坐标，使选择互斥并可反查。 -/
def tag (d : Domain α) (a : α) := (rows [[a]]).cross d

@[simp] theorem tag_iff (d : Domain α) (a x : α) (v : List α) :
    (d.tag a).accepts (x::v) ↔ x = a ∧ d.accepts v := by
  simp [accepts_iff,tag,enumerate]
  rw [and_comm, @eq_comm α a x]

theorem tag_disjoint (d e : Domain α) (a b : α) (ne : a ≠ b) (v : List α) :
    ¬ ((d.tag a).accepts v ∧ (e.tag b).accepts v) := by
  cases v with
  | nil => simp [accepts_iff,tag,enumerate]
  | cons x v =>
    rw [tag_iff,tag_iff]
    exact fun h => ne (h.1.1.symm.trans h.2.1)

/-- 成员判断以本次重新生成的域为准，先前绑定保持原序。 -/
def extend (d : Domain α) (bound next : List α) : Option (List α) :=
  if d.accepts next then some (bound ++ next) else none

theorem extend_iff (d : Domain α) (bound next z : List α) :
    d.extend bound next = some z ↔ next ∈ d.enumerate ∧ z = bound ++ next := by
  rw [← accepts_iff]
  unfold extend
  split <;> simp [*,@eq_comm (List α) (bound ++ next) z]

/-- 互异输入足够时，前 n 项同时见证组合和单射的非空性。 -/
theorem placement (n : Nat) (hand targets : List α) (hh : hand.Nodup) (ht : targets.Nodup)
    (hc : n ≤ hand.length) (tc : n ≤ targets.length) :
    ((choose n hand).cross (inject n targets)).accepts (hand.take n ++ targets.take n) := by
  rw [accepts_iff,enumerate,enumerate,enumerate,uniq_eq hh,uniq_eq ht]
  apply List.mem_flatMap.mpr
  refine ⟨hand.take n,(mem_selections _ _ _).mpr ⟨?_,List.take_sublist n _⟩,
    List.mem_map.mpr ⟨targets.take n,(mem_injections _ _ _ ht).mpr ⟨?_,?_,?_⟩,rfl⟩⟩
  · simp [Nat.min_eq_left hc]
  · simp [Nat.min_eq_left tc]
  · exact ht.sublist (List.take_sublist n _)
  · exact (List.take_sublist n _).subset

end Domain

/-- 一个坐标的填写者与额外可见席由不同字段给定。 -/
structure Coordinate (σ α : Type) where
  owners : List σ
  viewers : List σ
  options : List α
  deriving DecidableEq, Repr

abbrev Answer (σ α : Type) := List (List σ × α)

def joint (cols : List (Coordinate σ α)) (tests : List (Test α)) : Domain α :=
  .screen (.grid (cols.map (·.options))) tests

/-- 提交的组标签须逐坐标精确相同。未授权的输入、缺少坐标、错填他席均无边。 -/
def authorized (cols : List (Coordinate σ α)) (tests : List (Test α)) (a : Answer σ α) : Bool :=
  a.map Prod.fst == cols.map (·.owners) && (joint cols tests).accepts (a.map Prod.snd)

theorem authorized_iff (cols : List (Coordinate σ α)) (tests : List (Test α)) (a : Answer σ α) :
    authorized cols tests a ↔
      a.map Prod.fst = cols.map (·.owners) ∧ a.map Prod.snd ∈ (joint cols tests).enumerate := by
  simp [authorized,Domain.accepts_iff]

def privateParameters (cols : List (Coordinate σ α)) (a : Answer σ α) (s : σ) : List α :=
  (cols.zip a).filterMap fun (c,_,x) =>
    if s ∈ c.owners ∨ s ∈ c.viewers then some x else none

omit [DecidableEq α] in
theorem private_iff (cols : List (Coordinate σ α)) (a : Answer σ α) (s : σ) (x : α) :
    x ∈ privateParameters cols a s ↔
      ∃ c g, (c,g,x) ∈ cols.zip a ∧ (s ∈ c.owners ∨ s ∈ c.viewers) := by
  simp only [privateParameters,List.mem_filterMap]
  constructor
  · rintro ⟨⟨c,g,y⟩,m,ok⟩
    split at ok
    · cases ok
      exact ⟨c,g,m,by assumption⟩
    · contradiction
  · rintro ⟨c,g,m,h⟩
    exact ⟨(c,g,x),m,if_pos h⟩

/-- 缺少授权时没有私信，成功时只投影被授权的坐标。 -/
def deliver (cols : List (Coordinate σ α)) (tests : List (Test α)) (a : Answer σ α) (s : σ) :
    Option (List α) :=
  if authorized cols tests a then some (privateParameters cols a s) else none

theorem deliver_iff (cols : List (Coordinate σ α)) (tests : List (Test α))
    (a : Answer σ α) (s : σ) (out : List α) :
    deliver cols tests a s = some out ↔
      authorized cols tests a ∧ out = privateParameters cols a s := by
  unfold deliver
  split <;> simp [*,@eq_comm (List α) (privateParameters cols a s) out]

end Rule.Space
