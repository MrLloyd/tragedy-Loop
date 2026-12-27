import Rules.ProgressCult
import Rules.EventProgressTruth
namespace Rule.Progress
open Casting Deal Deal.Evidence Rule.Space Rule.Space.Cost Rule.Space.Safety Machine

theorem bit_value {lib s env x} (ok : Returns (eval lib s env x) .bit) :
    ∃ b, eval lib s env x = .ok (.b b) := by
  obtain ⟨_,value,t⟩ := ok
  obtain ⟨b,rfl⟩ := typed_bit t
  exact ⟨b,value⟩

theorem cond_bit {lib s env x y z value}
    (ok : eval lib s env (.cond x y z) = .ok value) : ∃ b, eval lib s env x = .ok (.b b) := by
  rw [eval.eq_6] at ok
  obtain ⟨_,x,h⟩ := ok_bind ok
  split at h <;> try contradiction
  exact ⟨_,x⟩

theorem nonempty_true {lib s x h value}
    (sequence : ∀ v, eval lib s [] x = .ok v → ∃ t xs, v = .many .seq t xs)
    (positive : Positive lib s x)
    (on : eval lib s [] (both (no (empty x)) h) = .ok value) :
    eval lib s [] (no (empty x)) = .ok (.b true) := by
  obtain ⟨_,e⟩ := cond_bit on
  have neg := Event.Evidence.flip_exact (b := empty x) (.inl rfl) e
  rw [empty,E.eq,eval.eq_5] at neg
  obtain ⟨_,length,_⟩ := ok_bind neg
  rw [E.size,eval.eq_4] at length
  obtain ⟨u,run,_⟩ := ok_bind length
  obtain ⟨t,xs,rfl⟩ := sequence _ run
  have nonempty : xs ≠ [] := fun q => positive t (by rw [run,q])
  simp [no,empty,E.eq,E.n,E.size,eval.eq_1,eval.eq_4,eval.eq_5,run,nonempty,
    Unary.apply,Binary.apply,Bind.bind,Except.bind,Pure.pure,Except.pure]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
theorem table_sequence {s v} (ran : eval Round.program.library s [] Round.forcedTable = .ok v) :
    ∃ t xs, v = .many .seq t xs := by
  have wire : Linked Round.program.library "G12.五强制" "_单位"
      (keep "五行" (Joint.product Round.jointT Round.fifthFactors) (Joint.row Round.jointT)
      (.call "G2.相容" (Round.jointMoves (Casting.v "五行")))) := ⟨_,_,rfl,rfl,rfl⟩
  rw [Round.forcedTable,unit_call wire,keep] at ran
  obtain ⟨_,_,_,_,eq,_⟩ := flat_trace ran
  exact ⟨_,_,eq⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
theorem force_rows : rows "五强制" = [Round.force false,Round.force true] := rfl

def available := no (empty Round.forcedTable)
def noVoters := empty (Joint.audience Round.jointT Round.forcedTable)

theorem force_decided {s} (verified : verify Round.program = .ok ())
    (full : Complete Round.program.schema (snapshot s))
    (positive : Positive Round.program.library (restrict Round.program.schema 33 (snapshot s))
      Round.forcedTable) : Decided Round.program s "五强制" := by
  let view := restrict Round.program.schema 33 (snapshot s)
  have first : Returns (eval Round.program.library view [] (both available noVoters)) .bit :=
    Event.Evidence.guard_value verified full force_rows (n := Round.force false) (List.mem_cons_self ..)
  obtain ⟨b,e⟩ := bit_value first
  have valid := nonempty_true (fun _ ran => table_sequence ran) positive e
  change eval Round.program.library view [] available = .ok (.b true) at valid
  rw [both,Death.eval_cond valid,if_pos rfl] at e
  have dual := Event.Evidence.flip_exact (b := no noVoters) (.inr rfl) e
  let key := fun n : Node => yes (eval Round.program.library
    (restrict Round.program.schema n.point (snapshot s)) [] n.guard)
  have a : key (Round.force false) = b := by
    change yes (eval Round.program.library view [] (both available noVoters)) = _
    rw [both,Death.eval_cond valid,if_pos rfl,e]
    cases b <;> rfl
  have c : key (Round.force true) = !b := by
    change yes (eval Round.program.library view [] (both available (no noVoters))) = _
    rw [both,Death.eval_cond valid,if_pos rfl,dual]
    cases b <;> rfl
  change ∃ n, (rows "五强制").filter key = [n]
  simp only [force_rows,List.filter_cons,List.filter_nil,a,c]
  cases b <;> simp

theorem force_progress {s} (verified : verify Round.program = .ok ())
    (full : Complete Round.program.schema (snapshot s)) (pc : s.pc = pcAt "五强制")
    (positive : Positive Round.program.library (restrict Round.program.schema 33 (snapshot s))
      Round.forcedTable) : Safety.Progress Round.program s := by
  apply by_node verified full pc (force_decided verified full positive)
  · intro n here on
    have mem := listed here on
    rw [force_rows] at mem
    rcases List.mem_cons.mp mem with rfl|tail
    · exact usable_auto rfl
    rw [List.mem_singleton] at tail
    subst n
    exact Event.Evidence.menu_usable (t := Round.jointT) (k := "G12.五强制") (title := "强制") rfl
      (Event.Evidence.yes_both (x := available) (y := no noVoters) on.2).2
  · intro n here on
    have mem := listed here on
    rw [force_rows] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl <;> exact connect_next (b := .unit ⟨"五提交",[]⟩) rfl

end Rule.Progress
