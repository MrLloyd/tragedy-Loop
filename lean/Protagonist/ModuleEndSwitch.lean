import Protagonist.ModuleEndRuleChoice

/-! 全程从复原、任意轮内步骤到 80 读取相同的 roundRule。
    WM.R11 有另主线且达到门槛时才改选；实际选中的规则仍在本模组。 -/
namespace Joint.ModuleSupport.Delta
open Rule Rule.Machine Rule.Space.Cost Rule.Space.Safety Rule.Progress Rule.Deal.Evidence
  Rule.Deal Rule.Casting SlotRelation CastStage Real Origin Origins
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

variable {a : String} {root u : State} {e : Section}
  {q : Query} {r : Seed} {g : Input} {d : Digits} {cap i : Nat}
  {env : Row} {raw : V} {old : List Message}


open StartRound
variable {s t x y : State} {k : String} {v : Joint.View} {b : Read}
    {pre tail xs : List Read} {n : Normal} {l : Label} {ms : List Message}

theorem no_switch : Round.program.nodes.all (fun n =>
    StartRound.outside.contains n.key || stableField n "roundRule") := by decide +kernel

theorem StartRound.Course.locked (course : Course a u t xs)
    (init : Start q (d.json r g) root) (reach : Reach Round.program root u) :
    t.now.lookup "roundRule" = u.now.lookup "roundRule" := by
  induction course with
  | nil => rfl
  | next prev hop inside _ ih =>
    obtain ⟨_,n,_,_,_,_,leg,_⟩ := hop.used init.1 (prev.trace.after reach)
    obtain ⟨k,pc,late⟩ := inside
    have ok := List.all_eq_true.mp no_switch _ leg.mem
    rw [Bool.or_eq_true,List.contains_iff_mem] at ok
    have key := same_pc (leg.pc.symm.trans pc)
    exact (leg.unchanged (ok.resolve_left (key.symm ▸ late))).trans ih

theorem AtEnd.cycle (h : AtEnd root a e u env raw old)
    (dec : Decoded r g cap i d) (init : Start q (d.json r g) root) :
    e.start.post.cycle = loopN u := by
  have read := received_time init.1 (Finale.initial_control init.1).1 h.reach h.seat (intact_origin dec init)
  rw [h.post,loopN,Invariant.nat,read.1]

theorem AtEnd.selected_y (h : AtEnd root v.seat e t env raw old)
    (dec : Decoded r g cap i d) (init : Start q (d.json r g) root)
    (rest : Reach Round.program t x) (other : q.header.m ≠ "FS") (active : ActiveY t k) :
    actualY (observed x q v) (exactScope r g d) e.start.post = some k ∧ RuleSide r.m k true := by
  obtain ⟨s,u,pre,b,tail,xs,course⟩ := during init.1 (intact_origin dec init) h.seat h.reach h.pc (by decide)
  obtain ⟨first,_,find,post⟩ := course.first dec init rest other
  obtain ⟨en,val,run,saved,hold⟩ := course.reset_at dec init
  have guard := course.guard dec init h.seat hold en
  obtain ⟨_,edge⟩ := course.step.real
  have read : (view 80 t).now.lookup "roundRule" = some val :=
    (window (by rfl)).trans ((course.course.locked init (.extend course.prev edge)).trans saved)
  have main := (h.board dec init).main
  rw [ActiveY,yHere,Casting.get,Death.eval_at_bin _ (field_now read) (field_now main)] at active
  rw [actualY,h.cycle dec init,find,Option.any_some,post]
  change (if lockedRule g.p (Received u v.seat) then _ else some g.p.y) = _ ∧ _
  rw [chosenRule,Death.eval_cond guard] at run
  split at run
  · rename_i yes
    have chosen := List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp yes).1
    obtain ⟨z,key,valid⟩ := alternate_given dec init chosen
    have field : (Source.view (snapshot s)).now.lookup "extra.y2" = some (CastWire.vKey "规则" g.p.y2) :=
      (visible_lookup (show grant Round.program.schema 310 .now "extra.y2" = some (.opt ruleT) from rfl) _).trans
        (configured dec init course.prev (k:="extra.y2") (by decide))
    have use : Rule.eval Round.program.library (Source.view (snapshot s)) en (ex "y2") =
        .ok (CastWire.vKey "规则" g.p.y2) := field_now field
    rw [use,key] at run;cases run
    change Except.ok (V.key "规则" z) = _ at active
    cases active
    rw [if_pos yes]
    change g.p.y2.or _ = _ ∧ _
    rw [key]
    exact ⟨rfl,valid⟩
  · rename_i no
    rw [eval.eq_1] at run;cases run
    change Except.ok (V.key "规则" g.p.y) = _ at active
    cases active
    rw [if_neg no]
    exact ⟨rfl,(sides_actual dec init).main⟩

end Joint.ModuleSupport.Delta
