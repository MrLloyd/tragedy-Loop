import Protagonist.Search

namespace Joint
open Lean Rule Machine

def Witness (h : Target) (s t : State) (d : Nat) : Prop :=
  ∃ ls : List Label, ls.length ≤ d ∧ replay Round.program s ls = .ok t ∧ exactView h t = true

/-- 成功路径的每次放置具备已经公开或本人已见的配对。该前提只量化
    真正到达目标的原始路径，不要求任意孤立标签都匹配目标。 -/
def PlacementLaw (h : Target) (root : State) : Prop :=
  ∀ ⦃s t u n l ls⦄, Reach Round.program root s →
    normalize Round.program s = .ok (some n) →
    step Round.program s l = .ok t → replay Round.program t ls = .ok u →
    exactView h u = true → PlacementEvidence h s n l

theorem firstHit_mem {f : α → Report} {xs : List α} {t}
    (ok : (firstHit f xs).hit = some t) : ∃ a ∈ xs, (f a).hit = some t := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rw [firstHit] at ok
    split at ok
    · exact ⟨x,by simp,ok⟩
    · obtain ⟨a,ha,e⟩ := ih ok
      exact ⟨a,List.mem_cons_of_mem x ha,e⟩

theorem firstHit_some {f : α → Report} {xs : List α} :
    (firstHit f xs).hit.isSome = true ↔ ∃ a ∈ xs, (f a).hit.isSome = true := by
  induction xs with
  | nil => simp [firstHit]
  | cons x xs ih =>
    rw [firstHit]
    split <;> rename_i h <;> simp [h, ih]

theorem search_sound {opts h s t d} (ok : (search opts h s d).hit = some t) :
    Witness h s t d := by
  induction d generalizing s with
  | zero =>
    rw [search] at ok
    split at ok
    · rename_i e
      have eq : s = t := Option.some.inj ok
      exact ⟨[],by simp,by simp [replay,eq],eq ▸ e⟩
    · split at ok <;> contradiction
  | succ d ih =>
    rw [search] at ok
    split at ok
    · rename_i e
      have eq : s = t := Option.some.inj ok
      exact ⟨[],by simp,by simp [replay,eq],eq ▸ e⟩
    split at ok
    · contradiction
    cases hn : normalize Round.program s with
    | error e => simp [hn] at ok
    | ok on =>
      cases on with
      | none => simp [hn] at ok
      | some n =>
        simp only [hn] at ok
        obtain ⟨l,hl,ex⟩ := firstHit_mem ok
        have legal := choicesWith_subset ((Space.mem_uniq ..).mp hl)
        simp only [edge] at ex
        cases he : execute Round.program s n l with
        | error e => simp [he] at ex
        | ok u =>
          simp only [he,explored] at ex
          obtain ⟨ls,len,r,hit⟩ := ih ex
          have e := edge_iff.mpr ⟨n,hn,legal,he⟩
          exact ⟨l::ls,by simp [len],by simp [replay,e,Except.bind,r],hit⟩

theorem search_complete {opts h s t d root}
    (law : PlacementLaw h root) (reach : Reach Round.program root s)
    (w : Witness h s t d) : (search opts h s d).hit.isSome = true := by
  obtain ⟨ls,len,r,hit⟩ := w
  induction ls generalizing s d with
  | nil =>
    cases r
    rw [search.eq_def,if_pos hit]
    rfl
  | cons l ls ih =>
    have fit := fits_of_replay r hit
    cases d with
    | zero => simp at len
    | succ d =>
      rw [search]
      split
      · rfl
      simp only [fit, Bool.not_true, Bool.and_false, Bool.false_eq_true, if_false]
      cases e : step Round.program s l with
      | error why => simp [replay,e,Except.bind] at r
      | ok u =>
        simp only [replay,e,Except.bind] at r
        obtain ⟨n,hn,legal,he⟩ := edge_iff.mp e
        simp only [hn]
        apply firstHit_some.mpr
        refine ⟨l, (Space.mem_uniq ..).mpr (choicesWith_complete legal (law reach hn e r hit)), ?_⟩
        simp only [edge,he,explored]
        exact ih (.extend reach e) (by simpa using len) r

theorem search_iff {opts h root d} (law : PlacementLaw h root) :
    (search opts h root d).hit.isSome = true ↔ ∃ t, Witness h root t d := by
  constructor
  · intro ok
    obtain ⟨t,ht⟩ := Option.isSome_iff_exists.mp ok
    exact ⟨t,search_sound ht⟩
  · rintro ⟨t,w⟩
    exact search_complete law .initial w

end Joint
