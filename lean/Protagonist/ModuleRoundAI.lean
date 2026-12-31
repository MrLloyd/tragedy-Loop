import Protagonist.ModuleRoundWill
import Protagonist.ModuleEventAI
import Protagonist.ModuleRoundRelay
import Protagonist.ModuleNoticeSent

/-! 303 进入前，当前的 AI 发动必留下同轮同席可读的实际声明。
    逆向逐边核实 activeUse，三种申请路径均以同一步的发布列为证。 -/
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
open Rule.Friendly Rule.Ledger.Friend
variable {after : State} {key : Key} {arg : V} {m : Message}

open Rule.Friendly.Evidence Rule.Friendly.Evidence.Gift Origin.Track

def Declared (root : State) : Prop :=
  ∀ ⦃s t n l ms env mid raw old post wire arg⦄,
    Reach program root s → ActualStep s t n l ms → FromStep s n l ms env mid raw old post wire →
    t.pc = pcAt "拒绝判定" → n.node.point ∈ [53,200,205] →
    t.now.lookup "activeUse" = some (.just ((Ledger.Friend.holder ("AI",1)).pair arg)) →
    ∃ args, Message.mk who "友好声明" ("AI" :: toString 1 :: args) ∈ old

def heldKeys := ["拒绝判定","友好发动","友好提交"] ++ Track.remainder
def enters (n : Node) : Rule.Space.Cost.Target → Bool
  | .jump k => !heldKeys.contains k || (stableField n "loop" &&
      ((k == "拒绝判定" && [53,200,205].contains n.point) ||
       (heldKeys.contains n.key && (!(Gift.changes n).contains "activeUse" || n.key == "拒绝判定"))))
  | _ => true

theorem lodging : program.nodes.all fun n => n.effect.exits.all fun q =>
    enters n (target q.2) := by decide +kernel

def evidence (c : Context) (i : Nat) :=
  ∃ r ∈ c.notifications, r.prior.cycle = i ∧ r.kind = "友好声明" ∧ r.msg.2.head? = some "AI"

theorem recorded_AI (dec : Decoded z g cap i d) (init : Start q (d.json z g) root)
    (other : q.header.m ≠ "FS") (seat : v.seat ∈ who)
    (prev : Reach program root s) (act : ActualStep s u n l ms) (rest : Reach program u t)
    (same : loopN u = loopN s)
    (step : FromStep s n l ms env mid raw old post wire)
    (decl : ∃ args, Message.mk who "友好声明" ("AI" :: toString 1 :: args) ∈ old) :
    evidence (observed t q v) (loopN u) := by
  obtain ⟨args,hit⟩ := decl
  obtain ⟨r,inside,msg⟩ := receipt_in (a := v.seat) (m := ("友好声明","AI" :: toString 1 :: args))
    step rfl ⟨_,hit,seat,rfl⟩
  have full := follow (.extend prev act.edge) rest
  have sent := (active_reads (Finale.initial_control init.1).1 full v.seat r).mpr
    ⟨_,_,_,_,_,prev,act.norm,act.lab,act.ran,act.sent,inside,rest⟩
  have label : r.kind = "友好声明" := congrArg Prod.fst msg
  have all : r ∈ (observed t q v).notifications := by
    simp only [observed,extract,beq_eq_false_iff_ne.mpr other,Bool.false_eq_true,if_false]
    exact List.mem_filter.mpr ⟨sent,by rw [relevant,label];rfl⟩
  refine ⟨r,all,?_,label,by rw [msg];rfl⟩
  have safe := intact_origin dec init
  have first := received_time init.1 (Finale.initial_control init.1).1 prev seat safe
  rcases (step_clock init.1 prev act.norm act.lab step seat safe _ first).2 _ _ inside with before|after
  · rw [same,before,loopN,Invariant.nat,first.1]
  · have last := received_time init.1 (Finale.initial_control init.1).1 (.extend prev act.edge) seat safe
    rw [loopN,Invariant.nat,last.1]
    rw [step.recorded act.ran,Received,visible_record,List.foldl_append,after]; rfl

theorem trail_AI (dec : Decoded z g cap i d) (init : Start q (d.json z g) root)
    (other : q.header.m ≠ "FS") (seat : v.seat ∈ who)
    (decl : Declared root)
    (prev : Reach program root s) (rest : Reach program s t)
    {k} (pc : s.pc = pcAt k) (member : k ∈ heldKeys) :
    Gift.Valid s (fun x => ∀ arg, x = (Ledger.Friend.holder ("AI",1)).pair arg →
      evidence (observed t q v) (loopN s)) := by
  induction prev generalizing k with
  | initial =>
    rw [←same_pc ((Finale.initial_control init.1).2.symm.trans pc)] at member
    exact False.elim ((by decide : "首队长" ∉ heldKeys) member)
  | @extend s u l prev edge ih =>
    obtain ⟨n,ms,act⟩ := advance_step edge
    obtain ⟨_,g,out,leg⟩ := act.transit init.1 prev
    have shape := List.all_eq_true.mp (List.all_eq_true.mp lodging _ leg.mem) (g,out) leg.entry
    rw [leg.jump pc] at shape
    simp only [enters,List.contains_iff_mem,member,Bool.not_eq_true',Bool.eq_false_iff,
      Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at shape
    have holds := shape.resolve_left (fun h => h (List.contains_iff_mem.mpr member))
    have same : loopN u = loopN s := by simp only [loopN,Invariant.nat,leg.unchanged holds.1]
    rcases holds.2 with ⟨key,point⟩|⟨early,carry⟩
    · intro x held arg eq
      subst x
      obtain ⟨_,_,_,_,_,_,step⟩ := from_step init.1 prev act.norm act.lab act.sent
      exact recorded_AI dec init other seat prev act rest same step
        (decl prev act step (pc.trans (congrArg pcAt key)) point held)
    · rw [same]
      exact response_or_keep leg.run leg.bound leg.mem
        (carry.imp_left fun ne h => ne (List.contains_iff_mem.mpr h))
        (ih (follow (.extend .initial edge) rest) leg.pc early)


theorem declarations_at (init : Flow.beginGame program extra j = .ok root) : Declared root := by
  intro s t n l ms env mid raw old post wire arg prev act step pc point held
  by_cases sister : n.node.point = 205
  · exact relay_forward step act.ran sister held
  exact Notice.Use.announcing init prev act.norm act.lab step act.ran pc
    (by simpa [sister] using point) held

theorem called_AI (dec : Decoded z g cap i d) (init : Start q (d.json z g) root)
    (other : q.header.m ≠ "FS") (seat : v.seat ∈ who)
    (prev : Reach program root s) (rest : Reach program s t)
    (pc : s.pc = pcAt "七调用") :
    Reason (observed t q v) z (loopN s + 1) := by
  cases prev with
  | initial => exact False.elim ((by decide : "首队长" ≠ "七调用")
      (same_pc ((Finale.initial_control init.1).2.symm.trans pc)))
  | @extend sourceState _ l prev edge =>
    obtain ⟨n,env,g,dest,leg⟩ := transit Invariant.installed_verify init.1 prev edge
    have good := List.all_eq_true.mp (List.all_eq_true.mp ai_paths _ leg.mem) (g,dest) leg.entry
    rw [leg.jump pc,aiGate] at good
    have second := (Bool.and_eq_true_iff.mp good).2
    simp only [bne_self_eq_false,Bool.false_or,Bool.and_eq_true,beq_iff_eq] at second
    have gate := leg.guard
    rw [sameE_eq second.2,aiTest,both] at gate
    rcases Event.Bound.cond_result gate with ai|bad
    case inr => rw [E.b,eval.eq_1] at bad;cases bad
    rw [Rule.Progress.view,Rule.Source.actual_view leg.mem] at ai
    have permit : grant program.schema 310 .now "activeUse" = some (.opt useT) := by decide +kernel
    obtain ⟨val,m,ty⟩ := state_read (Invariant.reachable_layout init.1 prev).1 permit
    have access : (Rule.Source.view (snapshot sourceState)).now.lookup "activeUse" = sourceState.now.lookup "activeUse" :=
      visible_lookup permit _
    obtain ⟨z',later,ps,called⟩ := Notice.Use.stamp (i:=1) (by decide) ai ⟨_,access.trans m,ty⟩
    have earlier := trail_AI dec init other seat (declarations_at init.1) prev
      (follow (.extend .initial edge) rest) (leg.pc.trans (congrArg pcAt second.1)) (by decide)
    obtain ⟨r,mem,cycle,name,hit⟩ := earlier _ (access.symm.trans called) _ rfl
    have graph : program.nodes.all (fun n => n.key != "友好续行" || stableField n "loop") = true :=
      by decide +kernel
    have keep := List.all_eq_true.mp graph _ leg.mem
    simp only [second.1,bne_self_eq_false,Bool.false_or] at keep
    have same : loopN s = loopN sourceState := by simp only [loopN,Invariant.nat,leg.unchanged keep]
    exact .inr (List.any_eq_true.mpr ⟨r,mem,by simp [same,cycle,name,hit]⟩)

theorem originates (dec : Decoded z g cap i d) (init : Start q (d.json z g) root)
    (other : q.header.m ≠ "FS") (seat : v.seat ∈ who) :
    Originates root t (observed t q v) z := by
  apply causal init.1
  intro s u n l ms prev act rest beginAt live
  rcases beginAt with ⟨_,point⟩|key
  · exact event_301 dec init other seat prev act rest point live
  · obtain ⟨_,_,_,leg⟩ := act.transit init.1 prev
    exact called_AI dec init other seat prev (follow (.extend .initial act.edge) rest)
      (leg.pc.trans (congrArg pcAt key))

end Joint.ModuleSupport.Delta.StartRound
