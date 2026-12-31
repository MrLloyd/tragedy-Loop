import Protagonist.ModuleEventTrait

namespace Joint.ModuleSupport.Origin.Track
open Rule Rule.Agree Rule.Space.Cost Rule.Space.Safety Rule.Machine
  Rule.Deal Rule.Deal.Evidence SlotRelation CastStage Real Rule.Source Rule.Progress
open Rule.Casting hiding card
set_option maxRecDepth 26000
set_option maxHeartbeats 2400000

variable {q : Query} {r : Seed} {g : Input} {d : Digits} {cap i : Nat}
    {root s u t : State} {n sel : Normal} {l lbl : Label} {ms : List Message}
    {env en : Row} {mid post : Snapshot} {raw wire : V} {old : List Message}
    {lib : Library} {snap : Snapshot} {out input : V} {a k : String}
    {gate : E} {dest : Machine.Exit}

/-! 从选参前同一实盘取回 G3 的生者位置、护卫袋与不死集合。 -/
open Rule.Death

theorem people_link : Ledger.LiveLink afterRequest := ⟨_,_,rfl,rfl,rfl⟩

def guardsAt (p : Panel) (a : String) := List.replicate (p.count a "护") (cardV a)
def guardBag (p : Panel) (xs : List String) := reordered .bag (xs.flatMap (guardsAt p))
def immortals (r : Seed) (g : Input) (d : Digits) (p : Panel) (xs : List String) :=
  reordered .set ((xs.filter (immuneAt r g d p)).map cardV)

variable {p : Panel} {xs : List String}

theorem bag_count (p : Panel) (xs : List String) (k : String) :
    (guardBag p xs).count (cardV k) = xs.count k * p.count k "护" := by
  rw [guardBag,bag_order]
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.flatMap_cons,List.count_append,ih,List.count_cons,guardsAt]
    by_cases eq : k = a
    · subst k;simp [Nat.add_mul,Nat.add_comm]
    · rw [List.count_eq_zero_of_not_mem (by simp [cardV,eq])]
      simp [Ne.symm eq]

theorem immortal_iff (h : xs.Perm p.living) (mem : a ∈ p.living) :
    (immortals r g d p xs).contains (cardV a) = immuneAt r g d p a := by
  apply Bool.eq_iff_iff.mpr
  simp [immortals,reordered,arrange,cardV,h.symm.subset mem]

theorem measured (board : Board r g d s.now p snap) (dec : Decoded r g cap i d)
    (init : Start q (d.json r g) root) (reach : Reach Round.program root s)
    (mode : snap.now.lookup "m" = some (.key "模组" r.m))
    (read : eval afterRequest snap env live = .ok (.many .seq cardT (xs.map cardV)))
    (perm : xs.Perm p.living) :
    eval afterRequest snap env guardStock = .ok (.many .bag cardT (guardBag p xs)) ∧
    eval afterRequest snap env (.un (.cast .set)
      (Casting.keep "查不死卡" live cardT (immortal (v "查不死卡")))) =
      .ok (.many .set cardT (immortals r g d p xs)) := by
  have names := board.sites.listed dec init reach
  constructor
  · have exact_guards : eval afterRequest snap env
        (flat "持护卡" live cardT (.bin .replicate (pieces (v "持护卡") "护") (v "持护卡"))) =
        .ok (.many .seq cardT (xs.flatMap (guardsAt p))) := by
      apply flat_eval (by decide) read
      intro x mem prev
      have valid := listed dec init (names.active (perm.subset mem))
      let ctx := ("持护卡",cardV x)::("累计." ++ "持护卡",V.many .seq cardT prev)::env
      have key : eval afterRequest snap ctx (v "持护卡") = .ok (cardV x) := by rw [v,eval.eq_2];rfl
      exact eval_at_bin .replicate (board.counter valid (by decide) key "护") key
    exact eval_at_un (.cast .bag) exact_guards
  · refine eval_at_un (.cast .set) (show eval afterRequest snap env _ =
        .ok (.many .seq cardT ((xs.filter (immuneAt r g d p)).map cardV)) from ?_)
    refine keep_eval (by decide) read ?_ (by intros; rfl)
    intro x mem _
    have name := names.active (perm.subset mem)
    exact immune_test board name (listed dec init name) mode

theorem unique_people {vs : List Death.Coord}
    (board : Board r g d s.now p snap) (init : Start q (d.json r g) root)
    (reach : Reach Round.program root s)
    (actual : eval lib snap env Death.living = .ok (coords vs)) :
    (vs.map Prod.fst).Nodup := by
  obtain ⟨_,_,_,read,eq,sub⟩ := Ledger.keep_sublist actual
  unfold coords at eq
  cases eq
  rw [f,eval.eq_3,readAt] at read
  have pos := (Position.reachable_position init.1 reach).single
  rw [Invariant.uniqueKeys,Invariant.items,← board.loc,need_hit read] at pos
  have single := pos.sublist (sub.map Invariant.key)
  apply no_dupes cardV
  simpa only [List.map_map,Function.comp_def,Invariant.key,coord] using single

end Joint.ModuleSupport.Origin.Track
