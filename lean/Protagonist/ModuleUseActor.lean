import Protagonist.ModuleUseStamp

/-! 对同一次正式公开日期回查原始日历的唯一实体，允许公开事件有替代名称。 -/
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


open Joint.ModuleSupport.Origin

def daysOn := Casting.keep "日历" Casting.calendar dayT ((Deal.text (v "日历").first).eq (param 0))

theorem days_read {dates : Make.Calendar} {n : Nat}
    (cal : snap.now.lookup "calendar" = some (.many .seq dayT (dates.map day)))
    (read : ∀ env, eval lib snap env (param 0) = .ok (.key "文本" (toString n))) :
    eval lib snap env daysOn = .ok (.many .seq dayT ((todayRows dates n).map day)) := by
  refine keep_eval (by decide) (field_now cal) ?_ (fun x _ => by cases x; rfl)
  intro x _ vs
  obtain ⟨i,title,note,key,a⟩ := x
  rw [iter,E.eq,eval.eq_5,Deal.text,eval.eq_4,E.first,eval.eq_4,v,eval.eq_2,read]
  change Except.ok (V.b ((V.key "文本" (toString i)) == (.key "文本" (toString n)))) =
      Except.ok (V.b (i == n))
  simp only [Except.ok.injEq,V.b.injEq]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq,V.key.injEq,true_and]
  exact ⟨fun h => Option.some.inj (by rw [← decimal_index i,← decimal_index n,h]),fun h => h ▸ rfl⟩

theorem actual_actor {n : Nat} {title note key actor : String}
    (cal : snap.now.lookup "calendar" = some (.many .seq dayT (d.ordered.map day)))
    (read : ∀ env, eval lib snap env (param 0) = .ok (.key "文本" (toString n)))
    (onDay : d.ordered.lookup n = some (title,note,key,actor)) :
    eval lib snap env (Deal.text (dayActor chosenDay)) = .ok (.key "文本" actor) := by
  have occurs : (n,title,note,key,actor) ∈ todayRows d.ordered n := by
    obtain ⟨_,_,eq,_⟩ := List.lookup_eq_some_iff.mp onDay
    simp [todayRows,eq]
  obtain ⟨⟨i,b,c,k,p⟩,tail,eq⟩ := List.exists_cons_of_ne_nil
    (show todayRows d.ordered n ≠ [] by intro bad; rw [bad] at occurs; contradiction)
  have mem := List.mem_filter.mp (show (i,b,c,k,p) ∈ todayRows d.ordered n by rw [eq];simp)
  have date : i = n := beq_iff_eq.mp mem.2
  subst i
  cases Option.some.inj ((Calendar.read_back mem.1).symm.trans onDay)
  have rows := days_read (env:=env) cal read
  unfold daysOn at rows
  rw [Deal.text,dayActor,chosenDay,E.first,E.second,E.second,E.second,E.second,
    eval.eq_4,eval.eq_4,eval.eq_4,eval.eq_4,eval.eq_4,eval.eq_4,Casting.get,nth,E.n,
    eval.eq_5,eval.eq_5,rows,eq,List.map_cons,eval.eq_1]
  simp only [Casting.event,txt,E.key,E.pair,E.n,eval.eq_1,eval.eq_5,
    Bind.bind,Except.bind,Pure.pure,Except.pure,Binary.apply,Unary.apply]
  rfl

theorem selected_actor {v : Joint.View} {vs : Target} {num : String} {i' : Nat} {note : String}
    (cols : q.target = v :: vs) (dec : Decoded seed g cap i d) (init : Start q (d.json seed g) root)
    (use : ActualRead root t v.seat u) (msg : u.msg = ("当事人",[num,a]))
    (parsed : num.toNat? = some i') (onDay : q.header.calendar.lookup i' = some (title,note)) :
    ∃ note key, d.ordered.lookup i' = some (title,note,key,a) := by
  obtain ⟨s,_,_,_,_,_,mid,_,_,_,_,m,r⟩ := locate_read init use (by rw [msg];rfl)
  have kind : u.kind = "当事人" := congrArg Prod.fst msg
  have pos := r.pos
  rw [kind] at pos
  have point := beq_iff_eq.mp (show (_ == 203) = true from pos)
  obtain ⟨pc,rfl⟩ := at_203 init.1 r.prev r.norm r.origin point
  have name := r.name.trans kind
  have eq := r.args.trans msg
  rw [name] at eq
  have args : m.args = [num,a] := congrArg Prod.snd eq
  rcases from_active r.origin point r.inside (Or.inr (Or.inr name))
      with ⟨_,bad,_⟩ | ⟨_,bad,_⟩ | ⟨active,_,_,out,decoded⟩
  · exact False.elim ((by decide : "揭示" ≠ "当事人") (bad.symm.trans name))
  · exact False.elim ((by decide : "同身份" ≠ "当事人") (bad.symm.trans name))
  obtain ⟨n,read⟩ := actual_date init.1 r.prev pc active
  have term : num = toString n := by
    rw [day_args,Deal.fields,List.foldr_cons,E.cat,eval.eq_5,E.one,eval.eq_4,read] at out
    obtain ⟨_,head,tail⟩ := ok_bind out
    cases head
    obtain ⟨ys,_,endEq⟩ := ok_bind tail
    cases ys <;> try contradiction
    cases endEq
    rw [args] at decoded
    have h := decode_words decoded
    exact (V.key.inj (List.cons.inj h).1).2.symm
  rw [term,decimal_index] at parsed
  cases parsed
  obtain ⟨e,key,actor,scheduled⟩ := Calendar.scheduled cols init dec onDay
  have cal : (Source.view (snapshot s)).now.lookup "calendar" =
      some (.many .seq dayT (d.ordered.map day)) :=
    first_field (key:="calendar") (ty:=seqT dayT) dec init r.prev r.origin (by decide) rfl
  have actual := actual_actor (env:=active_env) cal read scheduled
  simp only [day_args,Deal.fields,List.foldr_cons,List.foldr_nil,E.cat,E.one,E.empty,eval.eq_5,
    eval.eq_4,eval.eq_1,read,actual] at out
  cases out
  rw [args] at decoded
  cases decoded
  exact ⟨_,_,scheduled⟩

end Joint.ModuleSupport.Notice.Use
