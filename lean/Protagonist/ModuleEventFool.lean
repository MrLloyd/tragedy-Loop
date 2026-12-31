import Protagonist.ModuleEventFoolCost

/-! 每条 MC 真事件的不安减少，向前唯一定位到实际完成后的愚者清除。
    不以没有观察到清除反推身份或事件尚未发生。 -/
namespace Joint.ModuleSupport.Origin.Track
open Rule Rule.Agree Rule.Space.Cost Rule.Space.Safety Rule.Machine
  Rule.Deal Rule.Deal.Evidence SlotRelation CastStage Real Rule.Source Rule.Progress
open Rule.Casting hiding card
set_option maxRecDepth 26000
set_option maxHeartbeats 2400000

variable {q : Query} {r : Seed} {g : Input} {d : Digits} {cap i : Nat}
    {root s u t : State} {n sel : Normal} {l lbl : Label} {ms : List Message}
    {env en : Row} {mid post : Snapshot} {raw wire : V} {old : List Message}
    {lib : Library} {snap : Snapshot} {out input : V} {a k : String}
    {gate : E} {dest : Machine.Exit}

open Delta Rule.Death Rule.Event.Evidence Rule.Space
variable {j : Lean.Json} {p p' : Panel} {e : Section} {row : Read} {v : Joint.View}
  {note key actor : String}

theorem cleared_debit (inside : k ∈ Origins.cleared row) : Debited row k "不安" := by
  obtain ⟨⟨⟨key,kind⟩,m⟩,mem,eq⟩ := List.mem_filterMap.mp inside
  dsimp only at eq
  split at eq
  · rename_i ok
    cases eq
    obtain ⟨tag,less⟩ := Bool.and_eq_true_iff.mp ok
    cases beq_iff_eq.mp tag
    exact ⟨m,mem,of_decide_eq_true less⟩
  · contradiction

theorem fool_result (dec : Decoded r g cap i d) (init : Start q (d.json r g) root)
    (loaded : ∃ p, Make.loadSlots r.m p = .ok g.p)
    (reach : Reach Round.program root t) (mem : e ∈ (observed t q v).events)
    (line : d.ordered.lookup e.date = some (e.code,note,key,actor)) :
    Origins.FoolOK (exactScope r g d) e ⟨key,actor⟩ := by
  unfold Origins.FoolOK
  split
  · trivial
  rename_i yes
  have mc : r.m = "MC" := by
    change ¬(r.m != "MC") = true at yes
    simpa using yes
  intro row inside k cleared
  have loss := cleared_debit cleared
  have kind := debit_kind init dec reach mem inside loss
  obtain ⟨s,u,n,l,ms,prev,act,pre,post,points,frame⟩ := Incident.from_body init dec reach mem inside kind
  obtain ⟨_,_,_,_,_,_,_,_,_,seat,_⟩ := Incident.rewind init dec reach mem inside
  have old := Supplies.reachable init.1 prev seat (intact_origin dec init)
  have new := Supplies.reachable init.1 (.extend prev act.edge) seat (intact_origin dec init)
  obtain ⟨m,positive,cost⟩ := loss
  rw [pre] at positive
  obtain ⟨_,off,amount⟩ := counter_card init.1 prev old positive (by decide)
  rw [post,← amount] at cost
  by_cases commit : n.node.point = 311
  · exact False.elim ((Nat.not_lt.mpr (no_debit311 dec init seat prev act commit old new off)) cost)
  rcases (except_batch init.1 prev act points commit).2 with same|⟨pt,paid⟩
  · obtain ⟨_,look,_⟩ := Ledger.reachable_stock init.1 prev
    rw [new.count _ _ _ (same.trans look),old.count _ _ _ look] at cost
    exact False.elim ((Nat.lt_irrefl _) cost)
  rcases pt with death|fool
  · obtain ⟨_,_,_,_,_,_,h⟩ := from_step init.1 prev act.norm act.lab act.sent
    obtain ⟨prior,slot,pool,_,_,input,data⟩ := from_debit init.1 prev act h (.inl death) paid
    have net := stock_flow h act.ran slot prior input old new k "不安" off
    rw [death] at data
    exact False.elim (no_debit312 (k:=k) dec init loaded mc prev act death data (by omega))
  have path := frame.resolve_left (by omega)
  obtain ⟨⟨reported,named,actual⟩,spent⟩ :=
    fool_paid dec init mc seat path line prev act fool paid off cost
  rw [pre,post]
  exact ⟨reported,named,spent,actual⟩

end Joint.ModuleSupport.Origin.Track
