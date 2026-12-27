import Inverse.RecoverPlanFields
import Inverse.OpeningDomain
import Inverse.OpeningQuery
import Inverse.PagingRadix
import Rules.ProgressCalendar

/-! 对应 docs/inverse/opening-rules.md 第 3 节。
    从原始制作的日历校验提取逐日见证，不预设日历顺序或当事人已登场。 -/
namespace Inverse.RecoverDay
open Lean Rule Rule.Casting Rule.Progress Rule.Space.Cost Rule.Space.Safety Rule.Deal.Evidence

set_option maxRecDepth 14000
set_option maxHeartbeats 1500000

structure Entry where
  day : Opening.Day
  eventId : String
  actor : String
  secret : String

def Entry.value (x : Entry) : V :=
  .pair (.n x.day.1) (.pair (.key "文本" x.day.2.1) (.pair (.key "文本" x.day.2.2)
    (.pair (.key "事件" x.eventId) (.pair (.key "当事人" x.actor) (.key "文本" x.secret)))))

def Entry.json (x : Entry) : Json := Json.mkObj [
  ("day",toJson x.day.1),("title",toJson x.day.2.1),("note",toJson x.day.2.2),
  ("event",toJson x.eventId),("actor",toJson x.actor),("secret",.str "")]

theorem Entry.mask (x : Entry) : Opening.maskDay x.value = ({x with secret := ""}).value := rfl

private theorem shape {v} (good : Typed v dayT) : ∃ x : Entry, v = x.value := by
  obtain ⟨_,_,rfl,a,t⟩ := typed_pair good
  obtain ⟨day,rfl⟩ := typed_nat a
  obtain ⟨_,_,rfl,b,t1⟩ := typed_pair t
  obtain ⟨label,rfl⟩ := typed_key b
  obtain ⟨_,_,rfl,c,t2⟩ := typed_pair t1
  obtain ⟨note,rfl⟩ := typed_key c
  obtain ⟨_,_,rfl,d,t3⟩ := typed_pair t2
  obtain ⟨eid,rfl⟩ := typed_key d
  obtain ⟨_,_,rfl,e,f⟩ := typed_pair t3
  obtain ⟨actor,rfl⟩ := typed_key e
  obtain ⟨secret,rfl⟩ := typed_key f
  exact ⟨⟨(day,label,note),eid,actor,secret⟩,rfl⟩

def Stored (r : Row) (xs : List Entry) : Prop :=
  r.lookup "calendar" = some (.many .seq dayT (xs.map Entry.value))

theorem stored {r} (valid : Valid r) : ∃ xs, Stored r xs := by
  have g : grant Casting.schema 0 .now "calendar" = some (seqT dayT) := rfl
  obtain ⟨_,look,typed⟩ := RecoverPlan.legal_field valid g
  obtain ⟨vs,rfl,good⟩ := typed_many typed
  have values : ∃ xs : List Entry, vs = xs.map Entry.value := by
    clear look typed
    induction vs with
    | nil => exact ⟨[],rfl⟩
    | cons x xs ih =>
      obtain ⟨d,rfl⟩ := shape (good x List.mem_cons_self)
      obtain ⟨ds,rfl⟩ := ih (fun _ h => good _ (List.mem_cons_of_mem _ h))
      exact ⟨d::ds,rfl⟩
  obtain ⟨xs,rfl⟩ := values
  exact ⟨xs,(visible_lookup g r).symm.trans look⟩

def Checked (r : Row) (x : Entry) : Prop :=
  eval incidentsAt (validView r) [("预定",x.value),("累计.预定",.b true),("_单位",.b true)]
    incidentOK = .ok (.b true)

theorem checked {r xs} (valid : Valid r) (raw : Stored r xs) :
    ∀ x ∈ xs, Checked r x := by
  have ok := (mandatory_checks valid).2
  unfold calendarOK at ok
  obtain ⟨_,_,e,all⟩ := all_witness (checked_each ok _ (List.mem_iff_getElem?.mpr ⟨1,rfl⟩))
  have g : grant Casting.schema 0 .now "calendar" = some (seqT dayT) := rfl
  have input : (validView r).now.lookup "calendar" = some (.many .seq dayT (xs.map Entry.value)) :=
    (visible_lookup g r).trans raw
  rw [calendar,field_now input] at e
  cases e
  exact fun x m => all _ (List.mem_map.mpr ⟨x,m,rfl⟩)

private def wellFormed : V → Bool
  | .pair (.key "模组" _) (.pair (.key "事件" _) (.key "文本" _)) => true
  | _ => false

private theorem catalog : Opening.incidentRows.all wellFormed = true := by decide +kernel

private theorem disj {lib s env a b} (run : eval lib s env (either a b) = .ok (.b true)) :
    eval lib s env a = .ok (.b true) ∨ eval lib s env b = .ok (.b true) := by
  obtain ⟨yes,test⟩ := cond_bit run
  rw [either,Death.eval_cond test] at run
  cases yes
  · exact .inr run
  · exact .inl test

/-- MZ.E3 的真实名可与公开名不同，其余事件必须逐字相等。 -/
theorem real_event {r : Row} {m x} (scope : r.lookup "m" = some (.key "模组" m))
    (h : Checked r x) :
    ∃ name, V.pair (.key "模组" m) (.pair (.key "事件" x.eventId) (.key "文本" name))
      ∈ Opening.incidentRows ∧ (name = x.day.2.1 ∨ x.eventId = "MZ.E3") := by
  unfold Checked incidentOK at h
  have known := checked_each h _ (List.mem_iff_getElem?.mpr ⟨2,rfl⟩)
  obtain ⟨_,_,e,_,table,mem,test⟩ := any_witness known
  rw [incidents,unit_call incidents_link] at table
  obtain ⟨entry,_,condition⟩ := presented table (x := e) ⟨_,_,_,rfl,mem⟩
  change e ∈ Opening.incidentRows at entry
  have row := List.all_eq_true.mp catalog _ entry
  unfold wellFormed at row
  split at row <;> try contradiction
  rename_i _ em eid label
  obtain ⟨_,proj,field⟩ := equal_values condition
  have g : grant Casting.schema 0 .now "m" = some scopeT := rfl
  have module : (validView r).now.lookup "m" = some (.key "模组" m) :=
    (visible_lookup g r).trans scope
  rw [field_now module] at field
  cases field
  simp only [v,E.first,eval.eq_2,eval.eq_4,List.lookup_cons,beq_self_eq_true,
    need,Unary.apply,Bind.bind,Except.bind,Except.ok.injEq,V.key.injEq,true_and] at proj
  obtain ⟨same,alt⟩ := checked_both test
  obtain ⟨_,id1,id2⟩ := equal_values same
  simp [incidentId,dayEvent,Entry.value,v,E.first,E.second,eval.eq_2,eval.eq_4,List.lookup_cons,
    need,Unary.apply,Bind.bind,Except.bind] at id1 id2
  subst_vars
  have id := (V.key.inj id2).2
  subst eid
  refine ⟨label,entry,?_⟩
  rcases disj alt with he|he
  · right
    obtain ⟨_,a,b⟩ := equal_values he
    simp [dayEvent,Entry.value,v,E.first,E.second,event,E.key,eval.eq_1,eval.eq_2,eval.eq_4,
      List.lookup_cons,need,Unary.apply,Bind.bind,Except.bind,Pure.pure,Except.pure] at a b
    subst_vars
    exact (V.key.inj b).2.symm
  · left
    obtain ⟨_,a,b⟩ := equal_values he
    simp [incidentTitle,dayTitle,Entry.value,v,E.first,E.second,eval.eq_2,eval.eq_4,
      List.lookup_cons,need,Unary.apply,Bind.bind,Except.bind] at a b
    subst_vars
    exact (V.key.inj b).2.symm

end Inverse.RecoverDay
