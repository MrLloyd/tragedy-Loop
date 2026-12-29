import Protagonist.SlotReads

namespace Joint.SlotValues
open Rule Rule.Casting Rule.Space.Safety SlotValid SlotRelation SlotRows SlotBridge

set_option maxHeartbeats 3000000

theorem excluded {r} (h : Valid r) {ns : List String}
    (hr : Formal.read r "F1.A" = .ok (.many .seq cardT (ns.map (V.key "卡")))) :
    ns.contains "临时工？" = false := by
  have loc : locate "F1.A" library = some (nameDef,afterA) := rfl
  have hn := ((root loc).mp hr).2.2.2.1
  obtain ⟨z,_,hb⟩ := binding (checks h).2.2
  have he := (nameEval r (("槽表",z)::unitRow)).trans hn
  rcases branch hb with ⟨_,ht⟩|⟨_,ht⟩
  · have test := firstTest ht
    change eval deps (view r) _ (.un .not (.bin .member names (.lit _))) = _ at test
    rw [eval,eval,he,eval] at test
    change Except.ok (ε := String) (V.b (!((ns.map (V.key "卡")).contains
      (.key "卡" "临时工？")))) = .ok (.b true) at test
    simpa [List.mem_map] using test
  · simp [E.b,eval,Pure.pure,Except.pure] at ht

def label : V → String
  | .pair (.key _ n) _ => n
  | _ => ""

/-- 逐次检查实际分配卡绑定。普通项恰追加一个同名结果，例外项追加空列。 -/
theorem oneCard {s a z u b} {n : String}
    (h : eval library s (env (.pair (.key "卡" n) b) a z) fullItem = .ok u) :
    ∃ t ws, u = .many .seq t ws ∧ ws.map label = [n].filter Make.ordinary := by
  let ρ := env (.pair (.key "卡" n) b) a z
  have first : eval library s ρ cardVar.first = .ok (.key "卡" n) := by
    unfold E.first cardVar v
    rw [eval,eval]; rfl
  have test : eval library s ρ (ordinary cardVar) = .ok (.b (Make.ordinary n)) := by
    unfold ordinary no E.has klist
    rw [eval,eval,eval,first]
    change Except.ok (ε := String) (V.b (![V.key "卡" "局外人",.key "卡" "模仿犯"].contains
      (.key "卡" n))) = _
    by_cases l : n = "局外人" <;> by_cases m : n = "模仿犯" <;>
      simp [Make.ordinary,l,m,Ne.symm] at *
  rcases branch h with ⟨ho,hf⟩|⟨ho,hf⟩
  · rw [test] at ho
    unfold E.one E.pair at hf
    rw [eval,eval,first,bindOK] at hf
    obtain ⟨_,hp,hh⟩ := hf
    rw [bindOK] at hp
    obtain ⟨_,hc,hp⟩ := hp
    cases hc
    rw [bindOK] at hp
    obtain ⟨_,_,hp⟩ := hp
    cases hp
    cases hh
    exact ⟨_,_,rfl,by simp [label,V.b.inj (Except.ok.inj ho)]⟩
  · rw [test] at ho
    rw [E.empty,eval] at hf
    cases hf
    exact ⟨_,_,rfl,by simp [V.b.inj (Except.ok.inj ho)]⟩

theorem sync (r : Row) {z out} (vs : List V) (ok : V.validItems castT vs = true)
    (ns : List String) (xs : List V) (eq : xs.map label = ns.filter Make.ordinary)
    (h : vs.foldlM (stepAt (view r) z fullItem) (.many .seq named xs) = .ok out) :
    ∃ ms : List String, ∃ ys, out = .many .seq named ys ∧
      vs.foldlM (addName r) (.many .seq cardT (ns.map (V.key "卡"))) =
        .ok (.many .seq cardT (ms.map (V.key "卡"))) ∧ ys.map label = ms.filter Make.ordinary := by
  induction vs generalizing ns xs with
  | nil => cases h; exact ⟨ns,xs,rfl,rfl,eq⟩
  | cons x vs ih =>
    simp only [V.validItems,Bool.and_eq_true,beq_iff_eq] at ok
    have ht := ok.1.1
    cases x <;> try contradiction
    rename_i c b
    have ha := (Ty.pair.inj ht).1
    cases c <;> try contradiction
    rename_i sort n
    have hs : sort = "卡" := Ty.key.inj ha
    subst sort
    rw [List.foldlM_cons,bindOK] at h
    obtain ⟨a,ha,h⟩ := h
    rw [push,bindOK] at ha
    obtain ⟨u,hu,ha⟩ := ha
    obtain ⟨_,ws,rfl,hw⟩ := oneCard hu
    cases ha
    obtain ⟨ms,ys,ho,hm,hy⟩ := ih ok.2 (ns ++ [n]) (xs ++ ws)
      (by rw [List.map_append,eq,hw,List.filter_append]) h
    refine ⟨ms,ys,ho,?_,hy⟩
    have one : ∀ u, addName r (.many .seq cardT u) (.pair (.key "卡" n) b) =
        .ok (.many .seq cardT (u ++ [.key "卡" n])) := by
      intro u
      simp [addName,acc,v,E.cat,E.one,E.first,eval,need,List.lookup_cons,
        Bind.bind,Except.bind,Pure.pure,Except.pure,Unary.apply,Binary.apply,V.pack,arrange]
    rw [List.foldlM_cons,one]
    simp only [List.map_append,List.map_cons,List.map_nil] at hm
    exact hm
theorem decode (ys : List V) (ok : V.validItems named ys = true) :
    ∃ ps, ys.mapM decodePair = .ok ps ∧ ps.map Prod.fst = ys.map label := by
  induction ys with
  | nil => exact ⟨[],rfl,rfl⟩
  | cons x ys ih =>
    simp only [V.validItems,Bool.and_eq_true,beq_iff_eq] at ok
    obtain ⟨ps,hp,eq⟩ := ih ok.2
    have ht := ok.1.1
    cases x <;> try contradiction
    rename_i a u
    obtain ⟨ta,tu⟩ := Ty.pair.inj ht
    cases a <;> try contradiction
    rename_i k n
    obtain ⟨s,hs⟩ := SlotFields.decodeSlot u tu (Bool.and_eq_true_iff.mp ok.1.2).2
    refine ⟨(n,s)::ps,?_,by simp [label,eq]⟩
    rw [List.mapM_cons,hp]
    simp [decodePair,hs,Bind.bind,Except.bind,Pure.pure,Except.pure]

def fullDef := pureDef "普通获配" (seqT named) Formal.resolved

theorem checked {r} (h : Valid r) :
    check schema 0 (fullDef :: library) = .ok () := by
  rw [check,(checks h).1]
  rfl

theorem values {r} (h : Valid r) {ns : List String}
    (hr : Formal.read r "F1.A" = .ok (.many .seq cardT (ns.map (V.key "卡")))) :
    ∃ ps, Formal.values r = .ok ps ∧ ps.map Prod.fst = ns.filter Make.ordinary := by
  have loc : locate "普通获配" (fullDef :: library) = some (fullDef,library) := rfl
  have hc := checked h
  obtain ⟨u,he,ht,hv⟩ := library_total (SlotReads.readable h.1) (check_sound hc)
    _ _ _ loc (.b true) ⟨rfl,rfl⟩
  have queryOk := (root (σ := schema) (p := 0) (s := ⟨r,[],[],[]⟩) (a := .b true)
    (x := u) loc).mpr ⟨hc,rfl,rfl,he,hv,ht⟩
  change eval library (view r) unitRow Formal.resolved = .ok u at he
  obtain ⟨z,_,hb⟩ := binding he
  unfold flat at hb
  rw [eval,bindOK] at hb
  obtain ⟨w,hw,hh⟩ := hb
  have hw' : eval afterA (view r) unitRow roster = .ok w := by
    change eval _ _ _ (.field .now "roster") = _ at hw ⊢
    rw [eval] at hw ⊢
    exact hw
  obtain ⟨tw,vw⟩ := rosterType h hw'
  cases w <;> try contradiction
  rename_i k t vs
  obtain ⟨rfl,rfl⟩ := Ty.many.inj tw
  simp only [E.empty,eval.eq_1,bindOK,Pure.pure,Except.pure,Except.ok.injEq] at hh
  obtain ⟨_,rfl,hh⟩ := hh
  rw [V.valid] at vw
  obtain ⟨ms,ys,rfl,hm,hy⟩ := sync r (z := z) vs (Bool.and_eq_true_iff.mp vw).2 [] [] rfl hh
  have hn : eval afterA (view r) unitRow nameDef.body =
      .ok (.many .seq cardT (ms.map (V.key "卡"))) := by
    change eval _ _ _ (.fold _ _ roster (.lit _) _) = _
    rw [eval,hw',eval]
    exact hm
  have la : locate "F1.A" library = some (nameDef,afterA) := rfl
  have sameNames := ((root la).mp hr).2.2.2.1
  change eval afterA (view r) unitRow nameDef.body = _ at sameNames
  rw [hn] at sameNames
  have eq := (V.many.inj (Except.ok.inj sameNames)).2.2
  have ident : ms = ns := by
    let keyName : V → String := fun x => match x with
      | .key _ n => n
      | _ => ""
    simpa [List.map_map,Function.comp_def,keyName] using congrArg (List.map keyName) eq
  subst ms
  rw [V.valid] at hv
  obtain ⟨ps,hp,ep⟩ := decode ys (Bool.and_eq_true_iff.mp hv).2
  refine ⟨ps,?_,ep.trans hy⟩
  unfold Formal.values
  rw [bindOK]
  exact ⟨_,queryOk,hp⟩

theorem load {r} (h : Valid r) (allow : AllowSlot) :
    ∃ g xs, Formal.load r allow = .ok (g,xs) :=
  SlotReads.load h (fun _ hr => ⟨excluded h hr,values h hr⟩) allow

end Joint.SlotValues
