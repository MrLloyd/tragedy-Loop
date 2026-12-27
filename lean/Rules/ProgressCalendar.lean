import Rules.ProgressChoose
namespace Rule.Progress
open Casting Deal Deal.Evidence Rule.Space Rule.Space.Cost Rule.Space.Safety

theorem group_excluded {id} (absent : id ∉ crowd) :
    ((crowd.map (V.key "事件")).contains (.key "事件" id)) = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨j,inList,e⟩ := List.mem_map.mp (List.contains_iff_mem.mp h)
  cases e
  exact absent inList

theorem incident_id {s env x} (moduleLL : s.now.lookup "m" = some (.key "模组" "LL"))
    (run : eval incidentsAt s env incidents = .ok x)
    {item} (hit : Has item x) :
    ∃ k u name tail, item = .pair (.key k "LL") (.pair (.key u name) tail) ∧ name ∉ crowd := by
  rw [incidents,unit_call incidents_link] at run
  obtain ⟨mem,prev,condition⟩ := presented run hit
  have test := List.all_eq_true.mp observed.2 _ mem
  unfold individual at test
  split at test
  · obtain ⟨_,ev,field⟩ := equal_values condition
    rw [field_now moduleLL] at field
    cases field
    simp [v,E.first,eval.eq_2,eval.eq_4,List.lookup_cons,need,Bind.bind,Except.bind,Unary.apply] at ev
    obtain ⟨rfl,rfl⟩ := ev
    exact ⟨_,_,_,_,rfl,by simpa using test⟩
  · contradiction

theorem day_real {s env day}
    (moduleLL : s.now.lookup "m" = some (.key "模组" "LL"))
    (run : eval incidentsAt s (("预定",day)::env) incidentOK = .ok (.b true)) :
    ∃ t xs, s.now.lookup "roster" = some (.many .seq t xs) ∧ xs ≠ [] := by
  unfold incidentOK at run
  have known := checked_each run _ (List.mem_iff_getElem?.mpr ⟨2,rfl⟩)
  have actor := checked_each run _ (List.mem_iff_getElem?.mpr ⟨3,rfl⟩)
  obtain ⟨_,_,e,prev,table,mem,test⟩ := any_witness known
  obtain ⟨k,u,name,tail,eq,noGroup⟩ := incident_id moduleLL table (item := e) ⟨_,_,_,rfl,mem⟩
  have same := (checked_both test).1
  obtain ⟨v',code,dayKey⟩ := equal_values same
  subst e
  simp only [incidentId,v,E.first,E.second,eval.eq_2,eval.eq_4,List.lookup_cons,beq_self_eq_true,
    need,Bind.bind,Except.bind,Unary.apply,Except.ok.injEq] at code
  subst v'
  have observed : eval incidentsAt s (("预定",day)::env) (dayEvent (v "预定")) =
      .ok (.key u name) := by
    simp [dayEvent,E.first,E.second,v,eval.eq_2,eval.eq_4,List.lookup_cons,need] at dayKey ⊢
    exact dayKey
  have absent : ((crowd.map (V.key "事件")).contains (.key u name)) = false := by
    apply Bool.eq_false_iff.mpr
    intro hit
    obtain ⟨_,h,e⟩ := List.mem_map.mp (List.contains_iff_mem.mp hit)
    cases e
    exact noGroup h
  have flag : eval incidentsAt s (("预定",day)::env)
      ((klist "事件" crowd).has (dayEvent (v "预定"))) = .ok (.b false) := by
    simp [E.has,klist,eval.eq_1,eval.eq_5,observed,Binary.apply,Bind.bind,Except.bind,
      Pure.pure,Except.pure,noGroup]
  unfold crowd at flag
  rw [Death.eval_cond flag,if_neg (by decide)] at actor
  obtain ⟨who,_⟩ := checked_both actor
  obtain ⟨_,_,card,_,listed,used,_⟩ := any_witness who
  change eval incidentsAt _ _ (expr "F1.A") = _ at listed
  rw [unit_call names_link,collect] at listed
  obtain ⟨t,xs,_,raw,e,_,back⟩ := flat_trace listed
  rw [roster,f,eval.eq_3,readAt] at raw
  cases look : s.now.lookup "roster" with
  | none => rw [look] at raw; contradiction
  | some a =>
    rw [look] at raw
    cases raw
    refine ⟨_,_,rfl,?_⟩
    intro empty
    subst xs
    cases e
    obtain ⟨_,mem,_⟩ := back card used
    contradiction


theorem calendar_roster {r t day ds}
    (valid : Valid r) (moduleLL : (validView r).now.lookup "m" = some (.key "模组" "LL"))
    (nonempty : (validView r).now.lookup "calendar" = some (.many .seq t (day::ds))) :
    ∃ k xs, (validView r).now.lookup "roster" = some (.many .seq k xs) ∧ xs ≠ [] := by
  have ok := (mandatory_checks valid).2
  unfold calendarOK at ok
  obtain ⟨_,_,e,all⟩ := all_witness (checked_each ok _ (List.mem_iff_getElem?.mpr ⟨1,rfl⟩))
  rw [calendar,field_now nonempty] at e
  cases e
  exact day_real moduleLL (all day (List.mem_cons_self ..))

end Rule.Progress
