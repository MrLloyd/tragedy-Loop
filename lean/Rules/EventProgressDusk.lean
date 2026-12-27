import Rules.EventProgressEntry

namespace Rule.Event.Evidence
open Casting Machine Space.Cost Space.Safety

private def fromThree (x y z : E) := both (no x) (both y (both z (.b true)))
private def four (a b c d : Bool) :=
  (a = true ∧ b = false ∧ c = false ∧ d = false) ∨
  (a = false ∧ b = true ∧ c = false ∧ d = false) ∨
  (a = false ∧ b = false ∧ c = true ∧ d = false) ∨
  (a = false ∧ b = false ∧ c = false ∧ d = true)

private theorem tests {lib s env x y z}
    (first : Returns (eval lib s env x) .bit)
    (second : Returns (eval lib s env (both (no x) (no y))) .bit)
    (third : Returns (eval lib s env (fromThree x y z)) .bit) :
    four (yes (eval lib s env x)) (yes (eval lib s env (both (no x) (no y))))
      (yes (eval lib s env (fromThree x y z))) (yes (eval lib s env (fromThree x y (no z)))) := by
  obtain ⟨a,h,t⟩ := first
  obtain ⟨i,rfl⟩ := typed_bit t
  have nx := flip_exact (b := no x) (.inr rfl) h
  unfold fromThree both at *
  simp only [h,Death.eval_cond nx] at second third ⊢
  cases i with
  | true => simp [E.b,four,yes,eval.eq_1,Pure.pure,Except.pure]
  | false =>
    change Returns (eval lib s env (no y)) .bit at second
    obtain ⟨a,g,t⟩ := second
    obtain ⟨j,rfl⟩ := typed_bit t
    have yv := flip_exact (b := y) (.inl rfl) g
    simp only [Bool.not_false,if_true,g,Death.eval_cond yv] at third ⊢
    cases j with
    | true => simp [E.b,four,yes,eval.eq_1,Pure.pure,Except.pure]
    | false =>
      change Returns (eval lib s env (.cond z (.b true) (.b false))) .bit at third
      obtain ⟨_,q,_⟩ := third
      rw [eval.eq_6] at q
      obtain ⟨a,k,q⟩ := ok_bind q
      cases a <;> try contradiction
      case b flag =>
        have nz := flip_exact (b := no z) (.inr rfl) k
        simp only [Bool.not_false,if_true,Death.eval_cond k,Death.eval_cond nz]
        cases flag <;> simp [E.b,four,yes,eval.eq_1,Pure.pure,Except.pure]

def curseAt (i : Nat) := (Dusk.nodes[i]?).getD (Flow.std "" 0 [] Flow.silent [])
def curseWho := Joint.audience Dusk.amountT (expr "HSA.地缚积")

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem dusk_rows : atKey Round.program "九强制" = [curseAt 0,curseAt 1,curseAt 4,curseAt 5] := rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem dusk_view (s : Snapshot) :
    restrict Round.program.schema 500 s = restrict Round.program.schema 501 s :=
  same_view (by unfold Registered; decide) (by unfold Registered; decide) s

theorem dusk_decided {s} (verified : verify Round.program = .ok ())
    (full : Complete Round.program.schema (snapshot s)) : Decided Round.program s "九强制" := by
  have h := guard_value verified full dusk_rows (n := curseAt 0) (by simp)
  have j := guard_value verified full dusk_rows (n := curseAt 1) (by simp)
  have l := guard_value verified full dusk_rows (n := curseAt 4) (by simp)
  have p : (curseAt 0).point = 500 := rfl
  have q : (curseAt 1).point = 500 := rfl
  have r : (curseAt 4).point = 501 := rfl
  rw [r,← dusk_view] at l
  have hit := tests (s := restrict Round.program.schema 500 (snapshot s))
    (x := Dusk.stop) (y := moduleIs "HSA") (z := empty curseWho) h j l
  have r' : (curseAt 5).point = 501 := rfl
  have same : four (accepted Round.program s (curseAt 0)) (accepted Round.program s (curseAt 1))
      (accepted Round.program s (curseAt 4)) (accepted Round.program s (curseAt 5)) := by
    unfold accepted
    rw [r,r',← dusk_view]
    exact hit
  change ∃ _, (atKey Round.program "九强制").filter (accepted Round.program s) = [_]
  rcases same with ⟨a,b,c,d⟩|⟨a,b,c,d⟩|⟨a,b,c,d⟩|⟨a,b,c,d⟩ <;> simp [dusk_rows,a,b,c,d]

theorem dusk_progress {s} (verified : verify Round.program = .ok ())
    (full : Complete Round.program.schema (snapshot s)) (pc : s.pc = pcAt "九强制") :
    Progress Round.program s := by
  apply by_node verified full pc (dusk_decided verified full)
  · intro n here on
    have mem := listed here on
    rw [dusk_rows] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl
    · exact usable_auto rfl
    · exact usable_auto rfl
    · exact usable_auto rfl
    · have c : yes (eval Round.program.library
          (restrict Round.program.schema (curseAt 5).point (snapshot s)) []
          (fromThree Dusk.stop (moduleIs "HSA") (no (empty curseWho)))) := on.2
      exact menu_usable (k := "HSA.地缚积") (title := "地缚") (t := Dusk.amountT) rfl
        (yes_both (yes_both (yes_both c).2).2).1
  · intro n here on
    have mem := listed here on
    rw [dusk_rows] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl
    · exact connect_next (b := .unit ⟨"九步尾",[]⟩) rfl
    · exact connect_fork (g := both (moduleIs "AHR") (f "world"))
        (a := .unit ⟨"九日槽",[]⟩) (b := .unit ⟨"九参数",[]⟩) verified full on.1 rfl
    · exact connect_next (b := .unit ⟨"九附身提交",[]⟩) rfl
    · exact connect_next (b := .unit ⟨"九附身提交",[]⟩) rfl

end Rule.Event.Evidence
