import Inverse.RecoverDayFields

namespace Inverse.RecoverDay
open Lean Rule Rule.Casting Rule.Progress Rule.Space.Cost Rule.Space.Safety Rule.Deal.Evidence

set_option maxRecDepth 14000
set_option maxHeartbeats 1500000

private theorem card_pairs : Constants.actorCards = .many .seq Constants.actorCardT
    (Deal.characterNames.map fun n => .pair (.key "当事人" n) (.key "卡" n)) := rfl

private theorem area_pairs : Constants.actorAreas = .many .seq Constants.actorAreaT
    (Opening.boards.map fun n => .pair (.key "当事人" n) (.key "区域" n)) := rfl

theorem listed {r} (valid : Valid r) (env : Row) :
    eval incidentsAt (validView r) env names =
      .ok (.many .seq cardT (Invariant.names r)) := by
  have g : grant Casting.schema 0 .now "roster" = some (seqT castT) := rfl
  obtain ⟨_,look,typed⟩ := RecoverPlan.legal_field valid g
  obtain ⟨vs,rfl,good⟩ := typed_many typed
  have raw := (visible_lookup g r).symm.trans look
  rw [Invariant.names,Invariant.items,raw]
  exact Ledger.names_exact names_link env look good

private theorem flag {s env} (x : Entry) :
    eval incidentsAt s (("预定",x.value)::env)
      ((klist "事件" crowd).has (dayEvent (v "预定"))) =
      .ok (.b (decide (x.eventId ∈ crowd))) := by
  have same : ((crowd.map (V.key "事件")).contains (.key "事件" x.eventId)) =
      decide (x.eventId ∈ crowd) := by
    simp [Bool.eq_iff_iff]
  simp [klist,E.has,dayEvent,Entry.value,v,E.first,E.second,eval.eq_1,eval.eq_2,
    eval.eq_4,eval.eq_5,List.lookup_cons,need,Unary.apply,Binary.apply,Bind.bind,
    Except.bind,Pure.pure,Except.pure,same]

/-- 非群众事件的当事人来自完整制作名单，不必已在首轮登场。 -/
theorem actor {r x} (valid : Valid r) (h : Checked r x) :
    if x.eventId ∈ crowd then x.actor ∈ Opening.boards
    else V.key "卡" x.actor ∈ Invariant.names r := by
  unfold Checked incidentOK at h
  have who := checked_each h _ (List.mem_iff_getElem?.mpr ⟨3,rfl⟩)
  erw [Death.eval_cond (flag x)] at who
  by_cases group : x.eventId ∈ crowd
  · rw [if_pos (decide_eq_true group)] at who
    rw [if_pos group]
    obtain ⟨_,_,pair,_,table,mem,same⟩ := any_witness who
    rw [area_pairs,eval.eq_1] at table
    cases table
    obtain ⟨n,hn,rfl⟩ := List.mem_map.mp mem
    obtain ⟨_,a,b⟩ := equal_values same
    simp [dayActor,Entry.value,v,E.first,E.second,eval.eq_2,eval.eq_4,List.lookup_cons,
      need,Unary.apply,Bind.bind,Except.bind] at a b
    subst_vars
    exact (V.key.inj b).2.symm ▸ hn
  · rw [if_neg (by simp [group])] at who
    rw [if_neg group]
    obtain ⟨_,_,card,_,raw,mem,test⟩ := any_witness (checked_both who).1
    rw [listed valid] at raw
    cases raw
    have pair : V.pair (.key "当事人" x.actor) card ∈
        Deal.characterNames.map (fun n => V.pair (.key "当事人" n) (.key "卡" n)) := by
      rw [cardActor,card_pairs] at test
      simpa [E.has,E.pair,dayActor,Entry.value,v,E.first,E.second,eval.eq_1,
        eval.eq_2,eval.eq_4,eval.eq_5,List.lookup_cons,beq_self_eq_true,need,Unary.apply,
        Binary.apply,Bind.bind,Except.bind,Pure.pure,Except.pure,Except.ok.injEq,
        V.b.injEq,List.contains_iff_mem] using test
    obtain ⟨_,_,eq⟩ := List.mem_map.mp pair
    rw [← (V.key.inj (V.pair.inj eq).1).2,(V.pair.inj eq).2]
    exact mem

def CoversRoster (r : Row) (ns : List String) : Prop :=
  ∀ who, V.key "卡" who ∈ Invariant.names r → who ∈ ns

/-- 原事件号与原当事人的规范占位 JSON 是该日的实际生成选项。 -/
theorem option {r m x ns} (valid : Valid r) (scope : r.lookup "m" = some (.key "模组" m))
    (cover : CoversRoster r ns) (h : Checked r x) :
    x.json ∈ Opening.options m ns x.day := by
  obtain ⟨label,mem,same⟩ := real_event scope h
  refine Opening.options_iff.mpr ⟨_,mem,rfl,same,x.actor,?_,rfl⟩
  have choice := actor valid h
  by_cases group : x.eventId ∈ crowd
  · rw [if_pos group] at choice
    exact (if_pos group : (if x.eventId ∈ crowd then Opening.boards else ns) =
      Opening.boards).symm ▸ choice
  · rw [if_neg group] at choice
    change x.actor ∈ (if x.eventId ∈ crowd then Opening.boards else ns)
    rw [if_neg group]
    exact cover _ choice

end Inverse.RecoverDay
