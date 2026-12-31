import Protagonist.ModuleRoundTrack
import Protagonist.ModuleEventPaired

/-! 正式 301 公告必由同一授权席读到一次。沿写入后的真实段列反查，
    只有已发生的 AHR.E10、LL.E10 才可提供非空遗言轨。 -/
namespace Joint.ModuleSupport.Delta.StartRound
open Rule Rule.Machine Rule.Space Rule.Space.Safety Rule.Space.Cost Rule.Casting Rule.Deal
  Rule.Deal.Evidence Rule.Progress Rule.Round Rule.Event.Evidence SlotRelation CastStage Origin
set_option maxRecDepth 25000
set_option maxHeartbeats 2900000

variable {j : Lean.Json} {root s t : State} {a : String} {n : Normal} {l : Label}
  {ms : List Message} {env : Row} {mid post : Snapshot} {raw wire : V}
  {old : List Message} {lib : Library} {snap : Snapshot}
variable {u x : State} {pre tail middle late : List Read} {e : Section} {r : Read}
    {z : Seed} {g : Input} {d : Digits} {cap i : Nat} {q : Query} {v : Joint.View}
open Origin.Track

theorem receipt_in {m : Msg} (step : FromStep s n l ms env mid raw old post wire)
    (valid : Action.relevant m = true)
    (inside : ∃ x ∈ old, a ∈ x.audience ∧ canon (x.kind,x.args) = m) :
    ∃ r ∈ slice s a ms, r.msg = m := by
  have hit : m ∈ Action.receipts a ms := by
    rw [(Action.published step.decoded step.publish step.published a).1]
    exact (wire_receipt valid).mpr inside
  obtain ⟨pre,tail,eq⟩ := List.append_of_mem (List.mem_filter.mp hit).1
  exact ⟨_,(records_iff _ _ _ _).mpr ⟨pre,m,tail,eq,rfl⟩,rfl⟩

theorem brief_made {title : String} {flag : Bool}
    (name : eval lib snap env Event.publicName = .ok (.key "文本" title))
    (read : eval lib snap env Event.publicResult = .ok raw)
    (dec : AsMessages raw old) (actual : eval lib snap env Event.passed = .ok (.b flag)) :
    Message.mk who "事件" [title,if flag then "发生" else "未发生"] ∈ old := by
  have joined : eval lib snap env (Origin.brief.cat Origin.basis) = .ok raw := read
  obtain ⟨x,y,left,right,append⟩ := Event.Bound.bin_result joined
  cases flag <;> simp only [Origin.brief,Death.announce,Death.everyone,Deal.fields,List.foldr_cons,
    List.foldr_nil,E.cat,E.one,E.empty,txt,E.key,E.pair,eval.eq_5,eval.eq_4,eval.eq_1,eval.eq_6,
    name,actual,Bind.bind,Except.bind,Pure.pure,Except.pure,Binary.apply,Unary.apply] at left
  all_goals
    cases left
    cases y <;> try contradiction
    cases append
    obtain ⟨_,_,_,eq,parsed⟩ := dec
    cases eq
    rw [messages,arrange,List.singleton_append,List.mapM_cons] at parsed
    obtain ⟨_,head,tail⟩ := ok_bind parsed
    obtain ⟨_,_,done⟩ := ok_bind tail
    cases done
    cases head
    exact List.mem_cons_self ..

theorem delivered_301 {title : String} {flag : Bool}
    (h : FromStep s n l ms env mid raw old post wire)
    (point : n.node.point = 301) (auth : a ∈ who)
    (name : eval program.library (Rule.Source.view mid) env Event.publicName = .ok (.key "文本" title))
    (actual : eval program.library (Rule.Source.view mid) env Event.passed = .ok (.b flag)) :
    ∃ r ∈ slice s a ms, r.msg = ("事件",[title,if flag then "发生" else "未发生"]) := by
  have shape := (at_301 h.node point).2.2
  have read := h.read
  rw [Rule.Source.actual_view h.node] at read
  apply receipt_in h rfl
  refine ⟨⟨who,"事件",[title,if flag then "发生" else "未发生"]⟩,?_,auth,rfl⟩
  rcases shape with basic|choice
  · rw [basic] at read
    exact brief_made name read (sequence h.decoded) actual
  · rw [choice] at read
    obtain ⟨_,_,_,_,_,right,_,p,rfl⟩ := cat_decode read h.decoded
    exact List.mem_append_right _ (brief_made name right p actual)


end Joint.ModuleSupport.Delta.StartRound
