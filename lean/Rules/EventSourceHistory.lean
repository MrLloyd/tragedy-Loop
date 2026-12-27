import Rules.EventSourceSerial

namespace Rule.Source
open Casting Space.Cost Space.Safety Machine Event.Evidence Death Invariant
set_option maxRecDepth 16000
set_option maxHeartbeats 800000

def Prepared (s : State) := ∀ k, s.pc = pcAt k →
  (k ∈ singleKeys → SingleReady s) ∧ (k ∈ batchKeys → ManyReady s)

theorem prepared_step {s u l}
    (full : Complete Round.program.schema (snapshot s))
    (edge : step Round.program s l = .ok u) (old : Old s) : Prepared u := by
  obtain ⟨n,norm,_,run⟩ := edge_iff.mp edge
  obtain ⟨_,_,m,_⟩ := normalized_offer norm
  obtain ⟨env,g,out,bound,hit,guard,land⟩ := Agree.taken_exit run
  intro k pc
  rw [pc] at land
  have valid := landing m hit land
  simp only [edgeOK,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true'] at valid
  constructor
  · intro node
    obtain ⟨fixed,pos⟩ := valid.1.resolve_left (by rw [List.contains_iff_mem.mpr node];decide)
    exact prepared_single full m run bound pos guard fixed
  · intro node
    obtain ⟨fixed,pos⟩ := valid.2.resolve_left (by rw [List.contains_iff_mem.mpr node];decide)
    exact prepared_many full m run pos fixed old

theorem old_step {c first s u l}
    (init : Flow.beginGame Round.program Round.extra c = .ok first)
    (prev : Reach Round.program first s) (edge : step Round.program s l = .ok u)
    (old : Old s) (pre : Prepared s) : Old u := by
  obtain ⟨n,norm,_,run⟩ := edge_iff.mp edge
  obtain ⟨_,_,m,_⟩ := normalized_offer norm
  obtain ⟨env,_,bound,_⟩ := executed_event run
  have full := (Invariant.reachable_layout init prev).1
  have p := pre _ (pc_key init prev norm)
  have valid := (checked m).2.1
  unfold Old
  simp only [usedCheck,Bool.or_eq_true,Bool.and_eq_true,List.contains_iff_mem] at valid
  rcases valid with ((fixed|now)|⟨⟨need,before⟩,write⟩)|⟨⟨need,before⟩,write⟩
  · rw [old_book run fixed];exact old
  · obtain ⟨mid,ids,v,read,e,r⟩ := committed full m run bound now
    have new : eval Round.program.library (view mid) (env ++ n.env) one =
        .ok (.many .seq .nat [V.n (fresh ids s.log.length)]) :=
      eval_at_un (.one .seq) (fresh_exact read.frozen _ _)
    have used : eval Round.program.library (view mid) (env ++ n.env) (f "used") =
        .ok (numbers ids) := Deal.Evidence.field_now read.frozen.1
    rw [current,E.cat,eval_at_bin .append new used] at e
    cases e
    rw [items,r]
    change (V.n (fresh ids s.log.length) :: ids.map V.n).Nodup
    rw [List.nodup_cons]
    refine ⟨?_,by rw [← read.book]; exact old⟩
    intro h
    obtain ⟨a,mem,z⟩ := List.mem_map.mp h
    exact Nat.ne_of_lt (above ids s.log.length a mem) (V.n.inj z)
  · obtain ⟨i,held,unseen⟩ := p.1 need
    obtain ⟨mid,ids,v,read,e,r⟩ := committed full m run bound write
    have slot := fields read source_visible.2.2.2 before held
    have new : eval Round.program.library (view mid) (env ++ n.env) (E.one .seq (f "serial")) =
        .ok (.many .seq .nat [V.n i]) := eval_at_un (.one .seq) (Deal.Evidence.field_now slot)
    have used : eval Round.program.library (view mid) (env ++ n.env) (f "used") =
        .ok (numbers ids) := Deal.Evidence.field_now read.frozen.1
    rw [Stock.usedNext,E.cat,eval_at_bin .append new used] at e
    cases e
    rw [items,r]
    change (V.n i :: ids.map V.n).Nodup
    rw [← read.book,List.nodup_cons]
    exact ⟨unseen,old⟩
  · obtain ⟨xs,held,free⟩ := p.2 need
    obtain ⟨mid,ids,v,read,e,r⟩ := committed full m run bound write
    have slot := fields read source_visible.2.2.1 before held
    have new : eval Round.program.library (view mid) (env ++ n.env) (f "sources") =
        .ok (.many .seq .nat xs) := Deal.Evidence.field_now slot
    have used : eval Round.program.library (view mid) (env ++ n.env) (f "used") =
        .ok (numbers ids) := Deal.Evidence.field_now read.frozen.1
    rw [allUsed,E.cat,eval_at_bin .append new used] at e
    cases e
    rw [items,r]
    change (xs ++ ids.map V.n).Nodup
    rw [← read.book]
    exact free

theorem reachable_used {c first s}
    (init : Flow.beginGame Round.program Round.extra c = .ok first)
    (reachable : Reach Round.program first s) : Old s ∧ Prepared s := by
  induction reachable with
  | initial =>
    constructor
    · have seed : first.now.lookup "used" = some (numbers []) :=
        initial_field init (by decide) (by decide +kernel) rfl
      simp [Old,items,seed,numbers]
    · intro k pc
      rw [(Finale.initial_control init).2] at pc
      cases pc
      have noOne : "首队长" ∉ singleKeys := by decide
      have noMany : "首队长" ∉ batchKeys := by decide
      simp [noOne,noMany]
  | extend prev edge ih =>
    exact ⟨old_step init prev edge ih.1 ih.2,
      prepared_step (Invariant.reachable_layout init prev).1 edge ih.1⟩

end Rule.Source
