import Protagonist.ModuleEndMzTable

/-! 203 按实际公告的第二格登记。虚拟尸体只可能公告平民或丧尸。
    207 用忍者的选择值，218 用友好完成时的真实值。 -/
namespace Joint.ModuleSupport.Delta
open Rule Rule.Machine Rule.Space.Cost Rule.Space.Safety Rule.Progress Rule.Deal.Evidence
  Rule.Deal Rule.Casting SlotRelation CastStage Real Origin Origins
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

variable {a : String} {root u : State} {e : Section}
  {q : Query} {r : Seed} {g : Input} {d : Digits} {cap i : Nat}
  {env : Row} {raw : V} {old : List Message}


open StartRound
variable {s t x y : State} {k : String} {vis : Joint.View} {b : Read}
    {pre tail xs : List Read} {n : Normal} {l : Label} {ms : List Message}


namespace MzReport
open Rule.Agree Rule.Source Rule.Event.Evidence
open Rule.Space
variable {mid post : Snapshot} {wire : V} {j : Lean.Json}
  {num cycle : Nat} {title : String} {rs : List Read}
  {lib : Library} {snap : Snapshot} {v1 v2 : V} {expr : E} {val : V}

open Rule.Friendly Rule.Round Notice

open Announcement

theorem actual_role {args} (full : Complete program.schema mid)
    (msg : Use.Revealed (Rule.Source.view mid) args) :
    args[1]? = some k ↔
      eval active_lib (Rule.Source.view mid) active_env disclosedRole = .ok (.key "身份" k) := by
  obtain ⟨value,role⟩ := role_at full
  obtain ⟨name,read⟩ := name_at full
  obtain ⟨_,run,dec⟩ := msg
  simp only [Deal.fields,List.foldr_cons,List.foldr_nil,E.cat,E.one,E.empty,Deal.text,eval.eq_5,
    eval.eq_4,eval.eq_1,read,role] at run
  cases run
  have eq : args = [name,value] := (Except.ok.inj dec).symm
  rw [eq,role];simp

theorem non_virtual (mem : k ∈ permitted)
    (read : eval lib snap env disclosedRole = .ok (.key "身份" k)) :
    eval lib snap env (isVirtual disclosureName) = .ok (.b false) := by
  rcases or_cond read with ⟨virtual,value⟩|⟨real,value⟩
  · rcases Event.Bound.cond_result value with x|x <;>
      simp [role,E.key,eval.eq_1,Pure.pure,Except.pure] at x <;>
      subst k <;> simp [permitted] at mem
  exact real

theorem friendly_nodes : program.nodes.all fun n =>
    (![203,207,218].contains n.point || Rule.Source.prior n "revealed") &&
    (n.point != 203 || containsWrite n.effect.patch "revealed" (Casting.expr "G7.揭示记录")) &&
    (n.point != 207 || containsWrite n.effect.patch "revealed" (revealedAfter (.b true) disclosed fakeRole)) &&
    (n.point != 218 || containsWrite n.effect.patch "revealed" (revealedAfter revealTrigger actor useRole)) :=
  by decide +kernel

theorem access203 (h : FromStep s n l ms env mid raw old post wire)
    (full : Complete program.schema (snapshot s)) (point : n.node.point = 203)
    (ran : execute program s n l = .ok t) (auth : a ∈ who) (mem : k ∈ permitted) :
    changedAt s t a old k := by
  have shape := List.all_eq_true.mp friendly_nodes _ h.node
  simp only [point,Bool.and_eq_true,bne_self_eq_false,Bool.false_or] at shape
  obtain ⟨_,out,next⟩ := patch_at h ran (containsWrite_mem shape.1.1.2)
  rw [paired203] at out
  have input := entries_now h full (show Rule.Source.prior n.node "revealed" from shape.1.1.1)
  obtain ⟨_,_,before⟩ := h.before
  have midfull := install_complete full before
  rw [changedAt,written_iff input out next]
  apply or_congr_right
  constructor
  · rintro ⟨test,read⟩
    obtain ⟨args,inside,hit⟩ := disclosed_when h point (checked_both test).1
    exact ⟨_,inside,auth,rfl,(actual_role midfull hit).mpr read⟩
  · rintro ⟨m,inside,_,kind,yes⟩
    obtain ⟨run,msg,_⟩ := Use.actual_reveal h point inside kind
    have read := (actual_role midfull msg).mp yes
    refine ⟨?_,read⟩
    rw [trigger203,both,Death.eval_cond run,if_pos rfl,no,eval.eq_4,non_virtual mem read];rfl

theorem access207 (h : FromStep s n l ms env mid raw old post wire)
    (full : Complete program.schema (snapshot s)) (point : n.node.point = 207)
    (ran : execute program s n l = .ok t) (auth : a ∈ who) :
    changedAt s t a old k := by
  have shape := List.all_eq_true.mp friendly_nodes _ h.node
  simp only [point,Bool.and_eq_true,bne_self_eq_false,Bool.false_or] at shape
  obtain ⟨_,out,next⟩ := patch_at h ran (containsWrite_mem shape.1.2)
  have input := entries_now h full (show Rule.Source.prior n.node "revealed" from shape.1.1.1)
  obtain ⟨name,key,_,choice,record⟩ := (ninja_mark h full point ran auth).1
  rw [changedAt,written_iff input out next]
  simp [issued,choice,E.b,eval.eq_1,record,auth,Pure.pure,Except.pure]

theorem access218 (h : FromStep s n l ms env mid raw old post wire)
    (full : Complete program.schema (snapshot s)) (point : n.node.point = 218)
    (ran : execute program s n l = .ok t) (auth : a ∈ who) :
    changedAt s t a old k := by
  have shape := List.all_eq_true.mp friendly_nodes _ h.node
  simp only [point,Bool.and_eq_true,bne_self_eq_false,Bool.false_or] at shape
  obtain ⟨_,out,next⟩ := patch_at h ran (containsWrite_mem shape.2)
  have input := entries_now h full (show Rule.Source.prior n.node "revealed" from shape.1.1.1)
  rw [changedAt,written_iff input out next]
  have matchMsg := List.all_eq_true.mp completion_nodes _ h.node
  simp only [point,bne_self_eq_false,Bool.false_or,Bool.and_eq_true] at matchMsg
  have run := h.read
  rw [Rule.Source.actual_view h.node,sameE_eq matchMsg.1,Friendly.completionMessage] at run
  rcases or_cond run with ⟨trigger,output⟩|⟨trigger,output⟩
  · have role : ∃ k, eval program.library (Rule.Source.view mid) env useRole =
        .ok (.key "身份" k) := by
      rw [revealTrigger,either] at trigger
      rcases or_cond trigger with ⟨key,_⟩|⟨_,other⟩
      · exact ⟨_,role_of_trigger key⟩
      · exact ⟨_,role_of_trigger other⟩
    obtain ⟨key,current⟩ := role
    obtain ⟨name,_,msg⟩ := revealed output h.decoded current
    simp [issued,current,trigger,msg,auth]
  · rw [Flow.silent,E.empty,eval.eq_1] at output
    cases output
    have nil : old = [] := (Except.ok.inj h.decoded).symm
    simp [trigger,issued,nil]

end MzReport

end Joint.ModuleSupport.Delta
