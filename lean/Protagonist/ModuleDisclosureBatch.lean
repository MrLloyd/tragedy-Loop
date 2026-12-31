import Protagonist.ModuleDisclosureRead

namespace Joint.ModuleSupport.Disclosure
open Rule Rule.Machine Rule.Casting Rule.Space.Safety Rule.Space.Cost Rule.Deal.Evidence Origin Delta
set_option maxRecDepth 18000
set_option maxHeartbeats 1700000


def result (m : Message) := (m.audience == who) && History.resultKinds.contains m.kind

theorem took {lib snap env t} {xs : List Message}
    (raw : eval lib snap env (v "发布列") = .ok (.many .seq t (xs.map pack))) :
    eval lib snap env kept = .ok (.many .seq Deal.msgT ((xs.filter result).map pack)) := by
  have seq : (xs.filter result).map pack =
      xs.flatMap (fun m => if result m then [pack m] else []) := by
    clear raw
    induction xs with
    | nil => rfl
    | cons a xs ih => cases h : result a <;> simp [List.filter_cons,h,ih]
  rw [kept,keep,seq]
  apply flat_eval (by decide) raw
  intro m _ prev
  have same : ((.many .seq Deal.seatT (m.audience.map (V.key "席")) : V) == Constants.seats) =
      (m.audience == who) := by
    rw [Bool.eq_iff_iff,beq_iff_eq,beq_iff_eq]
    change V.many .seq Deal.seatT _ = V.many .seq Deal.seatT (who.map (V.key "席")) ↔ _
    simp only [V.many.injEq,true_and]
    exact List.map_inj_right (fun _ _ h => (V.key.inj h).2)
  have kind : (History.resultKinds.map (V.key "文本")).contains (.key "文本" m.kind) =
      History.resultKinds.contains m.kind := by
    simp [Bool.eq_iff_iff,List.contains_iff_mem]
  simp only [iter,E.empty,E.one,E.first,E.second,E.eq,E.has,E.b,Deal.seats,v,eval.eq_1,eval.eq_2,
    eval.eq_4,eval.eq_5,eval.eq_6,klist,both,List.lookup_cons,beq_self_eq_true,
    Bind.bind,Except.bind,Pure.pure,Except.pure,need,Unary.apply,Binary.apply,pack,same,kind,result]
  cases (m.audience == who) <;> cases History.resultKinds.contains m.kind <;> rfl

theorem marked {lib snap env t f ms} {xs : List Message}
    (raw : eval lib snap env (v "发布列") = .ok (.many .seq t (xs.map pack)))
    (flag : eval lib snap env (History.simultaneous (v "发布列")) = .ok f)
    (read : messages f = .ok ms) :
    ms = [] ∨ ms = [⟨who,"同时",(xs.filter result).map Message.kind⟩] := by
  have picked := took raw
  unfold kept at picked
  rw [History.simultaneous,eval.eq_7,picked] at flag
  simp only [Bind.bind,Except.bind] at flag
  rcases Rule.Event.Bound.cond_result flag with yes|no
  · right
    have kinds : ∀ env', eval lib snap
        (("本批结果",.many .seq Deal.msgT ((xs.filter result).map pack))::env')
        (collect "组员" (v "本批结果") Casting.textT (v "组员").second.first) =
        .ok (words ((xs.filter result).map Message.kind)) := by
      intro env'
      rw [words,List.map_map]
      apply Real.collect_eval (encode:=pack) (u:=Deal.msgT)
      · rw [v,eval.eq_2];rfl
      intro m _ _
      rw [E.first,E.second,eval.eq_4,eval.eq_4,v,eval.eq_2]
      rfl
    simp only [Deal.msg,Deal.seats,E.one,E.pair,txt,E.key,eval.eq_4,eval.eq_5,eval.eq_1,
      kinds,Bind.bind,Except.bind,Pure.pure,Except.pure,Binary.apply,Unary.apply] at yes
    cases yes
    simp only [messages,List.mapM_cons,List.mapM_nil,text_args] at read
    cases read;rfl
  · rw [E.empty,eval.eq_1] at no
    cases no;cases read;exact .inl rfl

def NoGroup (ms : List Message) := ∀ m ∈ ms, m.kind ≠ "同时"

theorem private_only {s env x ms}
    (ok : eval Round.program.library s env (expr "F4.身份变化") = .ok x)
    (read : AsMessages x ms) : NoGroup ms := by
  have link : Linked Round.program.library "F4.身份变化" "_单位" History.secret := ⟨_,_,rfl,rfl,rfl⟩
  rw [Progress.unit_call link] at ok
  have safe : Rule.Source.InPath (Tagged.AtPoint 0) kindPath x := by
    apply Tagged.clean_ok (allow := fun _ => false) (batch := false) _ _ (Tagged.none_acc _) _ ok
    · intros;contradiction
    · intros;contradiction
    · decide +kernel
  obtain ⟨_,_,_,rfl,h⟩ := read
  intro m mem eq
  obtain ⟨_,_,⟨_,_,_,e,found⟩,_⟩ := Tagged.message h mem
  cases e
  have test : Tagged.allowed 0 m.kind = true := safe _ ⟨_,_,_,rfl,found⟩ _ _ rfl _ _ rfl
  rw [eq] at test;contradiction

theorem NoGroup.combine {xs ys} (h : NoGroup xs) (g : NoGroup ys) : NoGroup (xs ++ ys) := by
  intro m mem
  exact (List.mem_append.mp mem).elim (h m) (g m)

theorem batch {s raw old wire ms d ds}
    (rawOk : messages raw = .ok old)
    (pub : eval Round.program.library s [("原消息",raw)] Round.program.publish = .ok wire)
    (dec : messages wire = .ok ms)
    (delta : eval deltaLib s unitEnv History.delta = .ok d)
    (change : messages d = .ok ds)
    (noOld : NoGroup old) (noDelta : NoGroup ds) :
    ∃ part col' tail, ms = part ++ col' ++ tail ∧ NoGroup (col' ++ tail) ∧
      (part = [] ∨ part = [⟨who,"同时",(col'.filter result).map Message.kind⟩]) := by
  change eval _ _ _ History.publish = _ at pub
  rw [History.publish,eval.eq_7] at pub
  obtain ⟨_,x,p⟩ := ok_bind pub
  cases Except.ok.inj ((delta_eval x).symm.trans delta)
  rw [eval.eq_7] at p
  obtain ⟨_,y,read⟩ := ok_bind p
  obtain ⟨_,_,part,tail,left,secret,decLeft,decSec,rfl⟩ := cat_decode read dec
  obtain ⟨_,_,pre,body,flag,field,decFlag,decBody,rfl⟩ := cat_decode left decLeft
  have q := private_only secret decSec
  cases raw <;> try contradiction
  rename_i k t xs
  cases k <;> try contradiction
  obtain ⟨t',ys,rfl⟩ := delta_seq delta
  rcases Rule.Event.Bound.cond_result y with b|b
  all_goals
    simp only [E.cat,eval.eq_5,v,eval.eq_2,List.lookup_cons,beq_self_eq_true,need,
      Bind.bind,Except.bind,Pure.pure,Except.pure] at b
    cases b
    obtain ⟨_,_,_,e,z⟩ := decBody
    rw [v,eval.eq_2] at field
    cases field
    cases e
    have flagRead := marked (xs:=body) (env:=_) (t:=_) (by
        rw [← exact_pack z,v,eval.eq_2];rfl) flag decFlag
    refine ⟨_,_,_,rfl,NoGroup.combine ?_ q,flagRead⟩
    rw [messages,arrange,List.mapM_append] at z
    obtain ⟨_,first,z⟩ := ok_bind z
    obtain ⟨_,last,z⟩ := ok_bind z
    cases z
  · cases Except.ok.inj (rawOk.symm.trans first)
    cases Except.ok.inj (change.symm.trans last)
    exact noOld.combine noDelta
  · cases Except.ok.inj (rawOk.symm.trans last)
    cases Except.ok.inj (change.symm.trans first)
    exact noDelta.combine noOld

end Joint.ModuleSupport.Disclosure
