import Rules.EventProgressPair

namespace Rule.Event.Evidence
open Casting Space.Cost Space.Safety Machine

def Registered (pt : Nat) := pt ∈ (Flow.slots ++ Round.pointBudget).map Prod.fst

private theorem all_reads {row access point} (hit : point ∈ access.map Prod.fst)
    {field} (mem : field ∈ Flow.fieldsFor row access) (w : View) :
    field.read.contains (point,w) = true := by
  obtain ⟨q,good,rfl⟩ := List.mem_map.mp hit
  unfold Flow.fieldsFor at mem
  rcases List.mem_append.mp mem with h|h <;> obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
  all_goals
    rw [List.contains_iff_mem]
    exact List.mem_flatMap.mpr ⟨q,good,by cases w <;> simp⟩

theorem same_view {a b} (ha : Registered a) (hb : Registered b) (s : Snapshot) :
    restrict Round.program.schema a s = restrict Round.program.schema b s := by
  have eq : grant Round.program.schema a = grant Round.program.schema b := by
    funext w k
    unfold grant
    cases h : Round.program.schema.find? (·.name == k) with
    | none => rfl
    | some field =>
      have mem : field ∈ Flow.fieldsFor (Flow.seed ++ Round.extra) (Flow.slots ++ Round.pointBudget) :=
        List.mem_of_find?_eq_some h
      simp only [Option.bind_some,Bind.bind,Option.bind,all_reads ha mem w,all_reads hb mem w]
  have views : visibleRow Round.program.schema a = visibleRow Round.program.schema b := by
    funext w r
    simp only [visibleRow,eq]
  simp only [restrict,views,eq]

def Opposite (a b : E) := a = no b ∨ b = no a
def OneOf (x y z : Bool) :=
  (x = true ∧ y = false ∧ z = false) ∨ (x = false ∧ y = true ∧ z = false) ∨
    (x = false ∧ y = false ∧ z = true)

theorem flip_exact {lib s env a b v} (op : Opposite a b)
    (e : eval lib s env a = .ok (.b v)) : eval lib s env b = .ok (.b (!v)) := by
  rcases op with rfl|rfl
  · rw [no,eval.eq_4] at e
    obtain ⟨u,r,e⟩ := ok_bind e
    cases u <;> try contradiction
    cases e
    simpa using r
  · exact Death.eval_at_un .not e

theorem decided_three {lib s env x nx y ny} (a : Opposite x nx) (b : Opposite y ny)
    (h : Returns (eval lib s env x) .bit) (j : Returns (eval lib s env (both nx y)) .bit) :
    OneOf (yes (eval lib s env x)) (yes (eval lib s env (both nx y)))
      (yes (eval lib s env (both nx ny))) := by
  obtain ⟨v,e,hv⟩ := h
  obtain ⟨u,rfl⟩ := typed_bit hv
  have dual := flip_exact a e
  rw [both,Death.eval_cond dual] at j
  rw [e,both,both,Death.eval_cond dual,Death.eval_cond dual]
  cases u with
  | true =>
    exact .inl ⟨rfl,by simp [yes,E.b,eval.eq_1,Pure.pure,Except.pure],
      by simp [yes,E.b,eval.eq_1,Pure.pure,Except.pure]⟩
  | false =>
    change Returns (eval lib s env y) .bit at j
    obtain ⟨v,g,typed⟩ := j
    obtain ⟨val,rfl⟩ := typed_bit typed
    have opposite := flip_exact b g
    simp only [Bool.not_false,if_true,g,opposite]
    cases val <;> simp [OneOf,yes]

theorem guard_value {p s k rows} (verified : verify p = .ok ())
    (full : Complete p.schema (snapshot s)) (actual : atKey p k = rows)
    {n} (row : n ∈ rows) :
    Returns (eval p.library (restrict p.schema n.point (snapshot s)) [] n.guard) .bit := by
  rw [← actual] at row
  obtain ⟨_,ch⟩ := verify_checked verified (List.mem_filter.mp row).1
  exact checked_eval ch full (vacuous _) ch.guard

theorem yes_both {lib s env x y} (h : yes (eval lib s env (both x y))) :
    yes (eval lib s env x) ∧ yes (eval lib s env y) := by
  rw [both,eval.eq_6] at h
  cases e : eval lib s env x with
  | error => rw [e] at h; contradiction
  | ok v =>
    rw [e] at h
    cases v <;> try contradiction
    case b test =>
      cases test with
      | false =>
        change yes (eval lib s env (.b false)) = true at h
        rw [E.b,eval] at h
        contradiction
      | true => exact ⟨rfl,h⟩

end Rule.Event.Evidence
