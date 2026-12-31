import Protagonist.ModulePlacedFriendly

/-! 218 友好完成。未触发、密钥与巫师三支均保留同一次身份判定。 -/
namespace Joint.ModuleSupport.Delta
open Rule Rule.Machine Rule.Space Rule.Space.Safety Rule.Space.Cost Rule.Casting Rule.Deal
  Rule.Deal.Evidence Rule.Progress Rule.Round SlotRelation CastStage Rule.Event.Evidence Origin
set_option maxRecDepth 24000
set_option maxHeartbeats 2100000

variable {s t : State} {a : String} {n : Normal} {l : Label}
  {ms : List Message} {env : Row} {mid post : Snapshot} {raw wire : V}
  {old : List Message} {lib : Library} {snap : Snapshot}

theorem completion_nodes : program.nodes.all fun n =>
    n.point != 218 || (sameE n.effect.messages Friendly.completionMessage &&
      Agree.containsWrite n.effect.patch "keyDays" (writesKey Friendly.keyRole)) := by decide +kernel

def EndMessage (snap : Snapshot) (env : Row) (old : List Message) :=
  old = [] ∨ ∃ a k, eval program.library snap env (Deal.text Friendly.actor) = .ok (.key "文本" a) ∧
    eval program.library snap env Friendly.useRole = .ok (.key "身份" k) ∧
    old = [⟨who,"揭示",[a,k]⟩]

theorem role_of_trigger {name}
    (on_ : eval lib snap env (Friendly.still name) = .ok (.b true)) :
    eval lib snap env Friendly.useRole = .ok (.key "身份" name) := by
  obtain ⟨_,x,y⟩ := equal_values (checked_both on_).2
  rw [role,E.key,eval.eq_1] at y;cases y
  exact x

theorem completion_mark (h : FromStep s n l ms env mid raw old post wire)
    (full : Complete program.schema (snapshot s)) (point : n.node.point = 218)
    (ran : execute program s n l = .ok t) (auth : a ∈ who) :
    EndMessage (Rule.Source.view mid) env old ∧ marked s t (rawKey a old) := by
  have shape := List.all_eq_true.mp completion_nodes _ h.node
  simp only [point,bne_self_eq_false,Bool.false_or,Bool.and_eq_true] at shape
  have clock := (time_usable h full (by rw [keyWrites,point];decide)).1
  obtain ⟨_,written,next⟩ := patch_at h ran (Agree.containsWrite_mem shape.2)
  have run := h.read
  rw [Rule.Source.actual_view h.node,sameE_eq shape.1,Friendly.completionMessage,
    Friendly.revealTrigger,either] at run
  rcases or_cond run with ⟨trigger,output⟩|⟨trigger,output⟩
  · rcases or_cond trigger with ⟨key,_⟩|⟨key,sorcerer⟩
    · have current := role_of_trigger key
      obtain ⟨name,actor,msg⟩ := revealed output h.decoded current
      refine ⟨Or.inr ⟨name,_,actor,current,msg⟩,?_⟩
      have known : rawKey a old := ⟨_,by rw [msg];exact List.mem_cons_self ..,auth,rfl,rfl⟩
      simpa only [known] using marked_on clock key written next
    · have current := role_of_trigger sorcerer
      obtain ⟨name,actor,msg⟩ := revealed output h.decoded current
      refine ⟨Or.inr ⟨name,_,actor,current,msg⟩,?_⟩
      have off : ¬rawKey a old := by simp [rawKey,msg]
      simpa only [off,Bool.false_eq_true] using marked_on clock key written next
  · rcases or_cond trigger with ⟨_,bad⟩|⟨key,_⟩
    · rw [E.b,eval.eq_1] at bad;cases bad
    rw [Flow.silent,E.empty,eval.eq_1] at output
    cases output
    have nil : old = [] := (Except.ok.inj h.decoded).symm
    refine ⟨Or.inl nil,?_⟩
    have off : ¬rawKey a old := by simp [rawKey,nil]
    simpa only [off,Bool.false_eq_true] using marked_on clock key written next

end Joint.ModuleSupport.Delta
