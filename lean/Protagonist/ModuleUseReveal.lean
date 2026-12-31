import Protagonist.ModuleUseDues
import Protagonist.ModuleDisclosureRead

/-! 203 的实发形状。在原消息解码处保留可选的非结果通知，
    不从已经按席位过滤过的消息串猜测原发报人。 -/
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
variable {key : Key} {z later ps : V} {j : Lean.Json}

theorem single_notice {wh args address watchers}
    (read : eval lib snap env (Flow.grantOne (Deal.msg wh k args)) = .ok raw)
    (dec : AsMessages raw old)
    (pub : eval lib snap env wh = .ok address)
    (aud : Machine.seats address = .ok watchers) :
    ∃ ts, old = [⟨watchers,k,ts⟩] ∧ ∃ x, eval lib snap env args = .ok x ∧
      Machine.keys "文本" x = .ok ts := by
  rw [Flow.grantOne,E.one,eval.eq_4] at read
  obtain ⟨_,pair,eq⟩ := ok_bind read
  obtain ⟨_,_,who,inner,rfl⟩ := Event.Routes.pair_run pair
  obtain ⟨_,_,tag,words,rfl⟩ := Event.Routes.pair_run inner
  rw [txt,E.key,eval.eq_1] at tag
  cases tag
  cases Except.ok.inj (who.symm.trans pub)
  cases eq
  obtain ⟨_,_,_,shape,h⟩ := dec
  cases shape
  rw [messages,List.mapM_cons] at h
  obtain ⟨_,one,rest⟩ := ok_bind h
  obtain ⟨_,empty,last⟩ := ok_bind rest
  obtain ⟨_,a,rest⟩ := ok_bind one
  obtain ⟨_,b,end_⟩ := ok_bind rest
  cases Except.ok.inj (a.symm.trans aud)
  cases end_
  cases last
  cases empty
  exact ⟨_,rfl,_,words,b⟩

def Revealed (snap : Snapshot) (args : List String) :=
  ∃ x, eval active_lib snap active_env (Deal.fields [disclosureName,Deal.text disclosedRole]) = .ok x ∧
    Machine.keys "文本" x = .ok args

theorem self_msg (run : eval Round.program.library snap env (expr "G7.公开") = .ok raw)
    (dec : AsMessages raw old) (test : Active snap normalDisclosure) :
    ∃ args, old = [Disclosure.reveal args] ∧ Revealed snap args := by
  rw [Rule.Progress.unit_call friendly_link,Friendly.effectMessages,firstOf,List.foldr_cons] at run
  unfold Active active_lib active_env at test
  rw [Death.eval_cond test,if_pos rfl] at run
  exact single_notice run dec (address:=Constants.seats) (by rw [Deal.seats,eval.eq_1];rfl) rfl

theorem actual_reveal (h : FromStep s n l ms env mid raw old post wire)
    (point : n.node.point = 203) (mem : m ∈ old) (kind : m.kind = "揭示") :
    Active (Source.view mid) normalDisclosure ∧ Revealed (Source.view mid) m.args ∧
      (old = [Disclosure.reveal m.args] ∨ ∃ ts, old = [Disclosure.choice ts,Disclosure.reveal m.args]) := by
  obtain ⟨test,_⟩ : Active (Source.view mid) normalDisclosure ∧ _ := by
    rcases from_active h point mem (.inl kind) with h|h|h
    · exact h
    · rw [h.2.1] at kind;contradiction
    · rw [h.2.1] at kind;contradiction
  have only : Round.program.nodes.filter (·.point == 203) =
      [Rule.Progress.row "友好提交" 0,Rule.Progress.row "友好提交" 1] := rfl
  have pos : n.node ∈ Round.program.nodes.filter (·.point == 203) :=
    List.mem_filter.mpr ⟨h.node,beq_iff_eq.mpr point⟩
  rw [only,List.mem_cons,List.mem_singleton] at pos
  have run := h.read
  rw [actual_view h.node] at run
  rcases pos with p|p <;> rw [p] at run
  · obtain ⟨args,e,yes⟩ := self_msg run (sequence h.decoded) test
    rw [e,List.mem_singleton] at mem
    subst m
    exact ⟨test,yes,.inl e⟩
  change eval _ _ _ ((Flow.grantOne (Deal.msg History.people "跟随" Flow.x.second)).cat
    (expr "G7.公开")) = _ at run
  obtain ⟨_,_,_,_,left,right,dec1,dec2,e⟩ := cat_decode run h.decoded
  obtain ⟨ts,first,_⟩ := single_notice (address:=.many .seq Deal.seatT
    (["0","1","2"].map (.key "席"))) (watchers:=["0","1","2"]) left (sequence dec1) (by rw [History.people,klist,eval.eq_1];rfl) rfl
  obtain ⟨args,last,yes⟩ := self_msg right dec2 test
  rw [first,last,List.singleton_append] at e
  rw [e,List.mem_cons,List.mem_singleton] at mem
  rcases mem with rfl|rfl
  · exact False.elim ((by decide : "跟随" ≠ "揭示") kind)
  exact ⟨test,yes,.inr ⟨ts,e⟩⟩

end Joint.ModuleSupport.Notice.Use
