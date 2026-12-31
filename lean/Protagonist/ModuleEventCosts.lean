import Protagonist.ModuleEventFrozen
import Protagonist.ModuleUseDues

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

/-! G3 的耗护明细由相同冻结结果逐个映射成实物扣项，
    这里只从非零耗量反推出真实在场的人。 -/
open Rule.Death Rule.Ledger

def charges (xs : List String) := xs.map (fun k => (((k,"护"),1) : Ledger.Count))
theorem cost_sum (xs : List String) (k : String) :
    measure (k,"护") (charges xs) = (xs.map cardV).count (cardV k) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [charges,List.map_cons,head_measure,List.map_cons,List.count_cons]
    unfold charges at ih
    rw [ih]
    by_cases h : x = k
    · subst k; simp [Nat.add_comm]
    · simp [cardV,h]

variable {b : FrozenInput} {p : Panel} {ps gs ds : List V} {amount : Nat} {hero : V}

theorem spenders (safe : Defenses r g d p b)
    (labels : ∀ k, k ∈ p.living → k ∈ characterNames)
    (verdict : Verdict b ps amount (V.pair (.many .set cardT ds) (.pair (.many .bag cardT gs) hero)))
    (typed : Elements gs cardT) :
    ∃ xs : List String, gs = xs.map cardV ∧ ∀ k ∈ xs, k ∈ characterNames := by
  obtain ⟨_,_,_,eq,each⟩ := verdict
  cases eq
  obtain ⟨xs,rfl⟩ := key_rows typed
  refine ⟨xs,rfl,?_⟩
  intro k mem
  have pos := List.count_pos_iff.mpr (List.mem_map_of_mem (f:=cardV) mem)
  change 0 < List.count (cardV k) (xs.map (V.key "卡")) at pos
  rw [(each k).2] at pos
  obtain ⟨⟨x,z⟩,inside,rfl⟩ := List.mem_map.mp (List.count_pos_iff.mp (Nat.pos_of_mul_pos_right pos))
  exact labels _ ((safe.exact x z).mp inside).1

theorem paid_rows {xs : List String} (valid : ∀ k ∈ xs, k ∈ characterNames)
    (run : eval lib snap env (Casting.expr "G3.冻结死亡") =
      .ok (V.pair (.many .set cardT ds) (.pair (.many .bag cardT (xs.map cardV)) hero))) :
    eval lib snap env Event.spent = .ok (cells (charges xs)) := by
  have input : eval lib snap env (E.un (.cast .seq)
      (Casting.expr "G3.冻结死亡").second.first) = .ok (.many .seq cardT (xs.map cardV)) := by
    rw [eval.eq_4,E.first,eval.eq_4,E.second,eval.eq_4,run];rfl
  rw [Event.spent,Ledger.cells,charges,List.map_map]
  refine collect_eval input ?_
  intro k mem prev
  let ctx := ("耗护",cardV k)::("累计." ++ "耗护",prev)::env
  have tag : eval lib snap ctx (v "耗护") = .ok (cardV k) := by rw [v,eval.eq_2];rfl
  have token_ : eval lib snap ctx (token "护") = .ok (.key "种类" "护") := by rw [token,E.key,eval.eq_1];rfl
  have unit : eval lib snap ctx (E.n 1) = .ok (.n 1) := by rw [E.n,eval.eq_1];rfl
  exact eval_at_bin .pair (eval_at_bin .pair (Ledger.card_value (by decide) tag (valid k mem)) token_) unit

end Joint.ModuleSupport.Origin.Track
