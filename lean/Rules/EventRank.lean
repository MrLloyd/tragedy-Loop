import Rules.EventProgressBounds

namespace Rule.Event.Evidence
open Machine Space.Cost Space.Safety Casting

def repeatKeys := triggers.map (fun row => row.1 ++ "再")
def repeatRank (s : State) := Invariant.nat s.now "sermons"

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1400000 in
theorem trigger_properties {key pt after} (row : (key,pt,after) ∈ triggers) :
    after ≠ key ++ "再" ∧ grant Round.program.schema (pt+1) .now "sermons" = some .nat := by
  have ok : triggers.all (fun r =>
      r.2.2 != r.1 ++ "再" && grant Round.program.schema (r.2.1 + 1) .now "sermons" == some .nat)
      = true := by decide +kernel
  have h := List.all_eq_true.mp ok _ row
  simpa using h

private theorem target_eq {lib s env tail src dst}
    (h : Machine.transfer lib s env tail (Flow.jump src) = .ok (pcAt dst)) :
    src = dst := by cases h; rfl

theorem repeat_reduces {c first s t l k} (verified : verify Round.program = .ok ())
    (init : Flow.beginGame Round.program Round.extra c = .ok first)
    (reach : Reach Round.program first s) (pc : s.pc = pcAt k) (repeatKey : k ∈ repeatKeys)
    (edge : step Round.program s l = .ok t) (again : t.pc = pcAt k) :
    repeatRank t < repeatRank s := by
  obtain ⟨⟨key,pt,after⟩,row,rfl⟩ := List.mem_map.mp repeatKey
  obtain ⟨neq,seen⟩ := trigger_properties row
  have full := (Invariant.reachable_layout init reach).1
  have only : atKey Round.program (key ++ "再") = [headAt key pt after 4] :=
    (actual_triggers _ _ _ row).later
  obtain ⟨node,active⟩ := decided_single (s := s) only rfl
  obtain ⟨n,norm,_,_,_,_,run⟩ := active_step verified full pc active edge
  obtain ⟨env,g,out,bound,hit,guard,land⟩ := Agree.taken_exit run
  have here : n.node = headAt key pt after 4 := by
    rw [norm]
    have mem := listed (active_node active).1 (active_node active).2
    rw [only,List.mem_singleton] at mem
    exact mem
  have writes : ("sermons",sub (f "sermons") (.n 1)) ∈ n.node.effect.patch := by
    rw [here];exact List.mem_cons_self ..
  obtain ⟨v,result,look⟩ := simple_lookup run bound (by rw [here];rfl) writes
  have point : n.node.point = pt + 1 := by rw [here];rfl
  rw [point] at result guard
  rw [again] at land
  rw [here] at hit
  change (g,out) ∈ Flow.fork (lt (.n 1) (f "sermons")) (key ++ "再") after at hit
  simp only [Flow.fork,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hit
  rcases hit with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · obtain ⟨_,_,one,read,ok⟩ := Event.Bound.bin_result guard
    rw [E.n,eval.eq_1] at one
    cases one
    rw [sub,eval.eq_5,read,E.n,eval.eq_1] at result
    rw [f,eval.eq_3,readAt,restrict,visible_lookup seen] at read
    obtain ⟨a,value,e⟩ := complete_reads full (pt+1) .now "sermons" .nat seen
    obtain ⟨x,rfl⟩ := typed_nat e
    have val : s.now.lookup "sermons" = some (.n x) := by
      rw [readAt,restrict,visible_lookup seen] at value
      exact need_hit value
    change need _ (s.now.lookup "sermons") = _ at read
    rw [val] at read
    cases read
    cases result
    have high : 1 < x := by simpa [Binary.apply] using ok
    simp [repeatRank,Invariant.nat,look,val]
    exact Nat.sub_lt (Nat.lt_trans (by decide) high) (by decide)
  · exact False.elim (neq (target_eq land))

end Rule.Event.Evidence
