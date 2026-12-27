import HistoryRules.View
import HistoryRules.Last

/-! A4、B。候选状态本身从不替换，只有本次有界判断可以重用。 -/
namespace HistoryRules
open Lean Rule Rule.Machine Inverse Inverse.Incremental

structure Plan where
  fields : State → Fields
  forward : ∀ {a ks s t u}, fields s ⊆ ks → Related a ks s t →
    u ∈ children Round.program s → ∃ v ∈ children Round.program t, Related a ks u v
  backward : ∀ {a ks s t v}, fields s ⊆ ks → Related a ks s t →
    v ∈ children Round.program t → ∃ u ∈ children Round.program s, Related a ks u v
  guide : Audience → String → State → Normal → Option Label

structure Counts where
  expanded : Nat := 0
  excluded : Nat := 0
  sharedHit : Nat := 0
  sharedMiss : Nat := 0
  guided : Nat := 0
  deriving ToJson, Repr

def Counts.add (x y : Counts) : Counts :=
  ⟨x.expanded + y.expanded, x.excluded + y.excluded, x.sharedHit + y.sharedHit,
    x.sharedMiss + y.sharedMiss, x.guided + y.guided⟩

structure Judgment where
  hit : Bool
  reads : Fields
  error : Option String := none
  counts : Counts := {}

def Valid (a : Audience) (h : String) (s : State) (b : Nat) (r : Judgment) :=
  ∀ ks, r.reads ⊆ ks → ∀ t, Related a ks s t → ∀ d,
    r.hit = true ↔ Possible a h d t b

variable {a : Audience} {h : String} {s : State} {b : Nat} {r : Judgment}

theorem Valid.here (check : Valid a h s b r) (c : Json) :
    r.hit = true ↔ Possible a h c s b :=
  check _ (fun _ m => m) _ (related_refl ..) c

def base (v : Result String) (h : String) : Judgment :=
  ⟨v.toOption == some h,viewFields,(match v with | .ok _ => none | .error e => some e),{}⟩

theorem base_iff (v : Result String) (h : String) :
    (base v h).hit = true ↔ v = .ok h := by
  cases v <;> simp [base, Except.toOption]

theorem base_zero (x : Incremental.Node a) (h : String) :
    Valid a h x.state 0 (base x.view h) := by
  intro ks sub t rel d
  rw [base_iff, possible_zero, x.valid, related_view _ d rel sub]

theorem base_yes (x : Incremental.Node a) (h : String) (b : Nat)
    (yes : (base x.view h).hit = true) : Valid a h x.state b (base x.view h) := by
  intro ks sub t rel d
  rw [yes, eq_self_iff_true, true_iff]
  exact ⟨0, Nat.zero_le _, t, by simp [layer],
    (related_view x.w.config d rel sub).symm.trans (x.valid.symm.trans ((base_iff ..).mp yes))⟩

/-- 目标不同的中间状态仍可能延伸成功。此处只把 B2 用于最后一步。 -/
def atLast (p : Plan) (x : Incremental.Node a) (h : String) : Judgment :=
  let f := lastCheck a h x.w.config x.state
  let z := base x.view h
  ⟨z.hit || f.hit,compact (viewFields ++ p.fields x.state),z.error <|> f.error,
    {expanded := 1, excluded := f.pruned}⟩

theorem last_valid (p : Plan) (x : Incremental.Node a) (h : String) :
    Valid a h x.state 1 (atLast p x h) := by
  intro ks sub t rel d
  have vf : viewFields ⊆ ks := fun _ m => sub (mem_compact.mpr (List.mem_append_left _ m))
  have sf : p.fields x.state ⊆ ks := fun _ m => sub (mem_compact.mpr (List.mem_append_right _ m))
  simp only [atLast,Bool.or_eq_true,base_iff,x.valid,related_view _ d rel vf,
    lastCheck_iff,possible_next,possible_zero]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨u,m,ok⟩
    obtain ⟨v,n,rv⟩ := p.forward sf rel m
    exact ⟨v,n,(related_view x.w.config d rv vf).symm.trans ok⟩
  · rintro ⟨v,n,ok⟩
    obtain ⟨u,m,rv⟩ := p.backward sf rel n
    exact ⟨u,m,(related_view x.w.config d rv vf).trans ok⟩

end HistoryRules
