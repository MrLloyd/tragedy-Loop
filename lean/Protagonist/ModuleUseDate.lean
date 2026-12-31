import Protagonist.ModuleUseRoute

/-! 承载“当事人”的参数只可能从日历自然数或本轮日期自然数转换。
    字符串转换宽松时，不能从 toNat? 成功反推原文无前导零。 -/
namespace Joint.ModuleSupport.Notice.Use
open Rule Rule.Agree Rule.Source Rule.Space.Cost Rule.Space.Safety Rule.Machine Rule.Deal.Evidence
  Rule.Casting Rule.Friendly Rule.Friendly.Evidence Rule.Friendly.Evidence.Gift
  Rule.Ledger.Friend CastStage SlotRelation
open Rule.Progress (Transit transit)
set_option maxRecDepth 22000
set_option maxHeartbeats 1500000

variable {seed : Seed} {g : Input} {d : Digits} {cap i : Nat} {q : Query}
    {root s t : State} {n : Normal} {l : Label} {ms : List Message}
    {env : Row} {mid post : Snapshot} {raw wire : V} {old : List Message} {m : Message}
    {a k title : String} {u : Read} {lib : Library} {snap : Snapshot}


theorem approval {root : State} {k : Key} {z after params}
    (req : Grant root ((holder k).pair (V.pair z (V.pair after params))))
    (first : k.2 ≠ 0) :
    ∃ s pt ρ out, Reach Round.program root s ∧ pt ∈ [53,200,205] ∧
      eval paramsLib (atPoint s pt) ρ (bodyFor k) = .ok out ∧ Has params out := by
  obtain ⟨s,pt,env,_,_,pre,loc,run⟩ := req
  rcases lookup_origin run with defaultValue | ⟨_,_,_,⟨o⟩⟩
  · simp only [emptyUse,Casting.card,Deal.area,txt,Round.args0,E.empty,E.key,E.pair,E.n,eval.eq_1,eval.eq_5] at defaultValue
    have eq := (V.pair.inj (show V.pair (.pair (.key "卡" "") (.n 0)) _ = _ from Except.ok.inj defaultValue)).1
    exact False.elim (first (V.n.inj (V.pair.inj eq).2).symm)
  have eq := o.value.symm
  simp only [V.pair.injEq] at eq
  obtain ⟨which,_,_,par⟩ := eq
  obtain ⟨arg,req,ran⟩ := extracted params_site o.offered
  obtain ⟨user,pair,h,_,tail⟩ := joined req
  obtain ⟨key,value,h',keyEq,_⟩ := joined tail
  have same := Except.ok.inj (keyEq.symm.trans o.key)
  rw [h,h',same,which,parameters,eval.eq_7] at ran
  obtain ⟨p,_,ran⟩ := ok_bind ran
  rw [eval.eq_7] at ran
  obtain ⟨w,_,ran⟩ := ok_bind ran
  let r : Row := [("友好同区",w),("友好同区他人",p),("申请",user.pair ((holder k).pair value))]
  have tag : eval paramsLib (atPoint s pt) r holderKey = .ok (holder k) := by
    rw [holderKey,requestArg,E.first,E.second,eval.eq_4,eval.eq_4,v,eval.eq_2];rfl
  exact ⟨s,pt,r,o.input,pre,loc,(pick_body tag parameterGroups).symm.trans ran,(congrArg (fun x => Has x o.input) par).mp o.mem⟩

theorem numbers {src x out}
    (source : ∀ v y, eval lib snap env src = .ok v → Has y v → ∃ n, y = .n n)
    (run : eval lib snap env (singletonArgs src) = .ok out) (seen : Has x out) :
    ∃ n : Nat, x = data [toString n] := by
  obtain ⟨_,_,_,inRows,rfl,each⟩ := Event.Routes.each_collected run
  obtain ⟨_,_,_,eq,mem⟩ := seen
  cases eq
  obtain ⟨n,found,_,made⟩ := each _ mem
  obtain ⟨i,rfl⟩ := source _ n inRows ⟨_,_,_,rfl,found⟩
  simp only [Deal.fields,List.foldr_cons,List.foldr_nil,E.cat,E.one,E.empty,
    Deal.text,v,eval.eq_5,eval.eq_4,eval.eq_2,eval.eq_1] at made
  cases made
  exact ⟨i,rfl⟩

theorem first_date {pt : Nat} (point : pt ∈ [53,200,205])
    (full : Rule.Space.Safety.Complete Round.program.schema (snapshot s))
    {src x out} (source : src = Deal.fieldsOf "日历项" Casting.calendar .nat ∨ src = f "inLoop")
    (run : eval lib (atPoint s pt) env src = .ok out) (hit : Has x out) : ∃ n, x = .n n := by
  have keys : ∀ pt ∈ [53,200,205],
      grant Round.program.schema pt .now "calendar" = some (seqT dayT) ∧
      grant Round.program.schema pt .now "inLoop" = some (seqT .nat) := by decide +kernel
  rcases source with rfl | rfl
  · obtain ⟨_,val,ty⟩ := Rule.Progress.state_read full (keys _ point).1
    obtain ⟨_,rfl,each⟩ := typed_many ty
    obtain ⟨_,_,_,read,rfl,all⟩ := Event.Routes.each_collected run
    rw [Casting.calendar,field_now ((visible_lookup (keys _ point).1 _).trans val)] at read
    cases read
    obtain ⟨_,_,_,eq,m⟩ := hit
    cases eq
    obtain ⟨row,mem,_,made⟩ := all x m
    obtain ⟨_,_,rfl,l,_⟩ := typed_pair (each _ mem)
    obtain ⟨n,rfl⟩ := typed_nat l
    rw [E.first,eval.eq_4,v,eval.eq_2] at made
    cases made
    exact ⟨_,rfl⟩
  · obtain ⟨_,val,ty⟩ := Rule.Progress.state_read full (keys _ point).2
    obtain ⟨_,rfl,each⟩ := typed_many ty
    rw [field_now ((visible_lookup (keys _ point).2 _).trans val)] at run
    cases run
    obtain ⟨_,_,_,eq,m⟩ := hit
    cases eq
    exact typed_nat (each _ m)

theorem date_text {j} (init : Flow.beginGame Round.program Round.extra j = .ok root)
    {k : Key} {z after params}
    (req : Grant root ((holder k).pair (V.pair z (V.pair after params))))
    (type : k = ("神灵",1) ∨ k = ("刑警",1)) : ∃ n : Nat, params = data [toString n] := by
  have first : k.2 ≠ 0 := by rcases type with rfl|rfl <;> decide
  obtain ⟨_,pt,ρ,_,pre,loc,run,seen⟩ := approval req first
  have full := (Invariant.reachable_layout init pre).1
  rcases type with rfl|rfl
  · exact numbers (src:=Deal.fieldsOf "日历项" Casting.calendar .nat)
      (fun _ _ => first_date loc full (.inl rfl)) run seen
  · exact numbers (src:=f "inLoop") (fun _ _ => first_date loc full (.inr rfl)) run seen

end Joint.ModuleSupport.Notice.Use
