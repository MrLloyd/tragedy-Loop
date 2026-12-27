import HistoryRules.Single

/-! E。余额两步的任意能力。调整顺序并在第一次成功时停止，查过的分支无需重算。 -/
namespace HistoryRules
open Lean Rule Rule.Machine Inverse Inverse.Incremental
variable {a : Audience}

def ordered (a : Audience) (h : String) (s : State) (n : Normal) : List Label :=
  match suggest a h s n with
  | some l => l :: n.labels.erase l
  | none => n.labels

theorem ordered_perm (a : Audience) (h : String) (s : State) (n : Normal) :
    n.labels.Perm (ordered a h s n) := by
  unfold ordered
  split
  next l eq => exact List.perm_cons_erase (suggest_legal eq)
  next => exact List.Perm.refl _

def scanUntil (f : Label → Option (Reply a)) : List Label → List (Reply a)
  | [] => []
  | l::ls =>
    match f l with
    | none => scanUntil f ls
    | some r => if r.value.hit then [r] else r :: scanUntil f ls

theorem scan_subset (f : Label → Option (Reply a)) (ls : List Label) :
    scanUntil f ls ⊆ ls.filterMap f := by
  induction ls with
  | nil => simp [scanUntil]
  | cons l ls ih =>
    rw [scanUntil, List.filterMap_cons]
    cases f l with
    | none => exact ih
    | some r =>
      by_cases yes : r.value.hit = true
      · simp [yes]
      · simp only [if_neg yes]; exact List.cons_subset_cons _ ih

theorem scan_full (f : Label → Option (Reply a)) (ls : List Label)
    (miss : ¬ ∃ r ∈ scanUntil f ls, r.value.hit = true) :
    scanUntil f ls = ls.filterMap f := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    rw [scanUntil] at miss ⊢
    rw [List.filterMap_cons]
    cases e : f l with
    | none => rw [e] at miss; exact ih miss
    | some r =>
      rw [e] at miss
      by_cases yes : r.value.hit = true
      · exact False.elim (miss ⟨r,by simp [yes],yes⟩)
      · simp only [if_neg yes] at miss ⊢
        exact congrArg (List.cons r) (ih (fun ⟨v,m,y⟩ => miss ⟨v,List.mem_cons_of_mem _ m,y⟩))

private theorem select_ok {h : String} (x : Incremental.Node a)
    (f : State → Reply a) (ok : ∀ u, Correct h (node a x.w u) 1 (f u))
    (ps : List (Reply a))
    (someParts : ps ⊆ (children Round.program x.state).map f)
    (allParts : (¬ ∃ r ∈ ps, r.value.hit = true) → (children Round.program x.state).map f ⊆ ps) :
    Correct h x 2 (keep x 2 (combine plan h x ps).value) := by
  apply keep_ok
  intro ks sub t rel d
  change compact (viewFields ++ plan.fields x.state ++ ps.flatMap (·.value.reads)) ⊆ ks at sub
  have vf : viewFields ⊆ ks := fun _ m =>
    sub (mem_compact.mpr (List.mem_append_left _ (List.mem_append_left _ m)))
  have sf : plan.fields x.state ⊆ ks := fun _ m =>
    sub (mem_compact.mpr (List.mem_append_left _ (List.mem_append_right _ m)))
  have small : ∀ r ∈ ps, r.value.reads ⊆ ks := by
    intro r m k hk
    exact sub (mem_compact.mpr (List.mem_append_right _ (List.mem_flatMap.mpr ⟨r,m,hk⟩)))
  simp only [combine,Bool.or_eq_true,base_iff,x.valid,related_view _ d rel vf,List.any_eq_true]
  rw [possible_next]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨r,m,yes⟩
    obtain ⟨u,mu,rfl⟩ := List.mem_map.mp (someParts m)
    obtain ⟨v,n,rv⟩ := plan.forward sf rel mu
    exact ⟨v,n,((ok u).valid ks (small _ m) v rv d).mp yes⟩
  · rintro ⟨v,n,yes⟩
    by_cases hit : ∃ r ∈ ps, r.value.hit = true
    · exact hit
    obtain ⟨u,m,rv⟩ := plan.backward sf rel n
    have hr := allParts hit (List.mem_map_of_mem (f := f) m)
    exact ⟨f u, hr, ((ok u).valid ks (small _ hr) v rv d).mpr yes⟩

def tryTwo (h : String) (x : Incremental.Node a) (n : Normal) : Reply a :=
  let parts := scanUntil (fun l => (execute Round.program x.state n l).toOption.map
    (fun u => walk plan h (node a x.w u) 1)) (ordered a h x.state n)
  keep x 2 (combine plan h x parts).value

theorem tryTwo_ok (h : String) (x : Incremental.Node a) (n : Normal)
    (eq : normalize Round.program x.state = .ok (some n)) :
    Correct h x 2 (tryTwo h x n) := by
  let f := fun u => walk plan h (node a x.w u) 1
  let g := fun l => (execute Round.program x.state n l).toOption.map f
  let ls := ordered a h x.state n
  have same (r : Reply a) : r ∈ ls.filterMap g ↔ r ∈ (children Round.program x.state).map f := by
    rw [children,eq]
    simp only [ls,g,List.mem_filterMap,List.mem_map,Option.map_eq_some',
      (ordered_perm a h x.state n).mem_iff]
    constructor
    · rintro ⟨l,m,u,e,hu⟩
      exact ⟨u,⟨l,m,e⟩,hu⟩
    · rintro ⟨u,⟨l,m,e⟩,hu⟩
      exact ⟨l,m,u,e,hu⟩
  apply select_ok x f (fun _ => walk_ok ..) (scanUntil g ls)
  · exact fun r m => (same r).mp (scan_subset _ _ m)
  · intro miss
    rw [scan_full _ _ miss]
    exact fun r m => (same r).mpr m

private def atPower (s : State) : Bool :=
  match s.pc with
  | .live (.run f) _ => ["五任意","九任意"].contains f.address
  | _ => false

def chooseTwo (h : String) (x : Incremental.Node a) (b : Nat) (m : Memo) :
    Reply a × Memo × Nat :=
  if b = 2 ∧ atPower x.state ∧ !(base x.view h).hit ∧ (base x.view h).error.isNone then
    match normalize Round.program x.state with
    | .ok (some n) => (tryTwo h x n,m,0)
    | _ => singleWorker.run h x b m
  else singleWorker.run h x b m

theorem chooseTwo_ok (h : String) (x : Incremental.Node a) (b : Nat) (m : Memo) :
    Correct h x b (chooseTwo h x b m).1 := by
  unfold chooseTwo
  split
  next cond =>
    split
    next n e => rw [cond.1]; exact tryTwo_ok h x n e
    next => exact follow_ok ..
  next => exact follow_ok ..

def optionalWorker : Worker Memo := ⟨emptyMemo,chooseTwo,chooseTwo_ok⟩

end HistoryRules
