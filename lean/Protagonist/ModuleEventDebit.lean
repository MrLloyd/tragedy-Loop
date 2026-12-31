import Protagonist.ModuleEventTally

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

/-! G3 的结果第一列是集合，第二列是袋。两者分别按成员和重数提取，
    不能把重复耗护简化为有无。 -/
open Rule.Death

def reordered (kind : Kind) (vs : List V) :=
  arrange kind (fun a b => decide ((Lean.toJson a).compress ≤ (Lean.toJson b).compress)) vs
def kills (b : FrozenInput) (ps : List V) (amount : Nat) (a : String) :=
  !ps.contains (cardV a) && decide (0 < (inflicted b amount a).2)
def addDead (b : FrozenInput) (ps : List V) (amount : Nat) (dead : List V) (a : String) :=
  if kills b ps amount a then reordered .set (dead ++ [cardV a]) else dead
def addCost (b : FrozenInput) (amount : Nat) (gs : List V) (a : String) :=
  reordered .bag (gs ++ reordered .bag (List.replicate (inflicted b amount a).1 (cardV a)))

variable {b : FrozenInput} {ps dead guards : List V} {z : String} {amount : Nat}

theorem receipt_row (links : DamageLinks lib)
    (run : process lib snap b ps amount (accumulator dead guards) (coord (a,z)) = .ok out) :
    out = accumulator (addDead b ps amount dead a) (addCost b amount guards a) := by
  have r := damage_row links run
  dsimp only at r
  let harm := inflicted b amount a
  let ctx : Row := [("实际",.pair (.n harm.1) (.n harm.2)),("卡位",coord (a,z)),
    ("两项",accumulator dead guards)] ++ arguments b ps amount
  have name : eval lib snap ctx (.first (.var "卡位")) = .ok (cardV a) := by
    rw [E.first,eval.eq_4,eval.eq_2];rfl
  have killed : eval lib snap ctx (.bin .and
      (.un .not (.has (.var "替死域") (E.first (.var "卡位"))))
      (.bin .lt (.n 0) (E.second (.var "实际")))) = .ok (.b (kills b ps amount a)) := by
    rw [eval.eq_5,eval.eq_4,E.has,eval.eq_5,eval.eq_2,name,eval.eq_5,E.n,eval.eq_1,E.second,
        eval.eq_4,eval.eq_2]
    rfl
  change eval lib snap ctx receipt = .ok out at r
  obtain ⟨_,_,first,second,rfl⟩ := Agree.pair_run r
  rw [accumulator,V.pair.injEq]
  constructor
  · rw [eval_cond killed] at first
    unfold addDead
    split at first <;> rename_i h
    · rw [if_pos h]
      rw [E.cat,eval.eq_5,E.first,eval.eq_4,eval.eq_2,E.one,eval.eq_4,name] at first
      exact (Except.ok.inj first).symm
    · rw [if_neg h]
      rw [E.first,eval.eq_4,eval.eq_2] at first
      exact (Except.ok.inj first).symm
  · rw [E.cat,eval.eq_5,E.second,eval.eq_4,eval.eq_2,eval.eq_4,eval.eq_5,E.first,
       eval.eq_4,eval.eq_2,name] at second
    exact (Except.ok.inj second).symm

@[simp] theorem dead_entry (b : FrozenInput) (ps : List V) (amount : Nat) (dead : List V)
    (a k : String) :
    cardV k ∈ addDead b ps amount dead a ↔
      cardV k ∈ dead ∨ (k = a ∧ kills b ps amount a = true) := by
  unfold addDead
  split <;> simp_all [reordered,arrange,cardV]

@[simp] theorem bag_order (x : V) (xs : List V) :
    (reordered .bag xs).count x = xs.count x :=
  (List.mergeSort_perm xs _).count_eq x

@[simp] theorem cost_entry (b : FrozenInput) (amount : Nat) (guards : List V)
    (a k : String) :
    (addCost b amount guards a).count (cardV k) = guards.count (cardV k) +
      (if k = a then (inflicted b amount a).1 else 0) := by
  rw [addCost,bag_order,List.count_append,bag_order]
  by_cases eq : k = a
  · subst k;simp
  · rw [if_neg eq]
    exact congrArg (Nat.add _) (List.count_eq_zero_of_not_mem (by simp [cardV,eq]))

theorem receipts (links : DamageLinks lib) (xs : List Death.Coord)
    (run : (xs.map coord).foldlM (process lib snap b ps amount)
      (accumulator dead guards) = .ok out) :
    ∃ ds gs, out = accumulator ds gs ∧
      ∀ k, (cardV k ∈ ds ↔ cardV k ∈ dead ∨
        (k ∈ xs.map Prod.fst ∧ kills b ps amount k = true)) ∧
        gs.count (cardV k) = guards.count (cardV k) +
          (xs.map Prod.fst).count k * (inflicted b amount k).1 := by
  induction xs generalizing dead guards with
  | nil =>
    cases run
    exact ⟨_,_,rfl,by simp⟩
  | cons x xs ih =>
    rcases x with ⟨a,z⟩
    rw [List.map_cons,List.foldlM_cons] at run
    obtain ⟨v,step,run⟩ := ok_bind run
    rw [receipt_row links step] at run
    obtain ⟨ds,gs,rfl,each⟩ := ih run
    refine ⟨ds,gs,rfl,fun k => ?_⟩
    obtain ⟨p,g⟩ := each k
    rw [dead_entry] at p
    rw [cost_entry] at g
    by_cases eq : k = a
    · subst k
      cases h : kills b ps amount a <;>
        simpa [h,List.count_cons,Nat.add_mul,or_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
          using And.intro p g
    · simpa [List.count_cons,eq,Ne.symm eq] using And.intro p g

def Verdict (b : FrozenInput) (ps : List V) (amount : Nat) (out : V) : Prop :=
  ∃ ds gs h, out = V.pair (.many .set cardT ds) (.pair (.many .bag cardT gs) h) ∧
    ∀ k, (cardV k ∈ ds ↔ k ∈ b.places.map Prod.fst ∧ kills b ps amount k = true) ∧
      gs.count (cardV k) = (b.places.map Prod.fst).count k * (inflicted b amount k).1

theorem resolution (links : DamageLinks lib) {rest : E}
    (run : eval lib snap (arguments b ps amount)
      (.bind "结果"
        (.fold "卡位" "两项" (E.first (E.first (.var "全批")))
          (.pair (.empty .set cardT) (.empty .bag cardT)) (.bind "实际" calculation receipt))
        (.pair (.first (.var "结果")) (.pair (.second (.var "结果")) rest))) = .ok out) :
    Verdict b ps amount out := by
  rw [eval.eq_7] at run
  obtain ⟨_,rows,finish⟩ := ok_bind run
  have src : eval lib snap (arguments b ps amount) (E.first (E.first (.var "全批"))) =
      .ok (coords b.places) := by
    simp only [E.first,eval.eq_4,eval.eq_2]
    rfl
  have ini : eval lib snap (arguments b ps amount)
      (.pair (.empty .set cardT) (.empty .bag cardT)) = .ok (accumulator [] []) := by
    rw [E.pair,E.empty,E.empty,eval.eq_5,eval.eq_1,eval.eq_1];rfl
  rw [eval_at_fold src ini] at rows
  obtain ⟨ds,gs,rfl,each⟩ := receipts links b.places (b:=b) (ps:=ps) (amount:=amount) rows
  obtain ⟨_,_,l,r,rfl⟩ := Agree.pair_run finish
  obtain ⟨_,_,g,_,rfl⟩ := Agree.pair_run r
  rw [E.first,eval.eq_4,eval.eq_2] at l; cases l
  rw [E.second,eval.eq_4,eval.eq_2] at g; cases g
  exact ⟨ds,gs,_,rfl,by simpa using each⟩

end Joint.ModuleSupport.Origin.Track
