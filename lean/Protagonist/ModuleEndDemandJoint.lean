import Protagonist.ModuleEndDemandTrigger

/-! 合并死亡提交、后续死时提交和其它非轮末节点。
    若提交后没有主死要求，同步保持旧盘无主死、未实收主死公告，
    并从新增的失败要求恢复同一步每个授权席收到的失败。 -/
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


namespace Prior
open Rule.Agree Rule.Source Rule.Event.Evidence
open Rule.Space
variable {mid post : Snapshot} {wire : V} {j : Lean.Json}
  {num cycle : Nat} {title : String} {rs : List Read}
  {lib : Library} {snap : Snapshot} {v1 v2 : V} {expr : E} {val : V}


theorem trigger_write (init : Flow.beginGame Round.program Round.extra j = .ok root)
    (prev : Reach Round.program root s) (act : ActualStep s t n l ms)
    (h : FromStep s n l ms env mid raw old post wire) (node : onTrigger n.node = true) :
    (demand t.now "主人公死亡" ↔ demand s.now "主人公死亡") ∧
    (demand t.now "失败" ↔ demand s.now "失败" ∨ fatal s) := by
  obtain ⟨flag,actual,test⟩ := death_test init prev h node
  have shape := node
  simp only [onTrigger,Bool.and_eq_true] at shape
  have sys := sync init prev h shape.1.1.1.1.2
  have link : Linked Round.program.library "G4.死时要求" "_单位" Dusk.failAfter :=
    ⟨_,_,rfl,rfl,rfl⟩
  obtain ⟨_,run,put⟩ := patch_at h act.ran (containsWrite_mem shape.1.2)
  rw [unit_call link] at run
  rcases or_cond run with ⟨yes,active⟩|⟨no,idle⟩
  · have hit := (checked_both yes).1
    rw [test] at hit
    have yes := actual.mpr (V.b.inj (Except.ok.inj hit))
    obtain ⟨same,xs,old⟩ := sys
    rw [E.cat,eval.eq_5,field_now (same.trans old),Death.words,eval.eq_1] at active
    cases active
    simp [yes,demand,Invariant.items,put,old,V.pack,arrange]
  · have same := passed sys idle put
    have eq (k) : demand t.now k ↔ demand s.now k := by
      rw [demand,demand,Invariant.items,Invariant.items,same]
    rw [eq,eq]
    refine ⟨Iff.rfl,(or_iff_left_of_imp ?_).symm⟩
    intro hit
    by_cases before : demand s.now "失败"
    · exact before
    cases actual.mp hit
    rw [both,Death.eval_cond (test _ _),if_pos rfl,Casting.no,eval.eq_4,
      sys.read _ (flag:=false) (by simp [before])] at no
    cases no

theorem moves (dec : Decoded r g cap i d) (init : Start q (d.json r g) root)
    (prev : Reach Round.program root s) (act : ActualStep s t n l ms)
    (seat : a ∈ who) (reset : n.node.key ≠ "复原") (stop : n.node.key ≠ "轮末")
    (none : ¬demand t.now "主人公死亡") :
    ¬demand s.now "主人公死亡" ∧
      (∀ b ∈ slice s a ms, b.kind ≠ "主人公死亡") ∧
      (demand t.now "失败" → demand s.now "失败" ∨ sentFailure (slice s a ms)) := by
  obtain ⟨_,_,_,_,_,_,h⟩ := from_step init.1 prev act.norm act.lab act.sent
  have shape := List.all_eq_true.mp all_moves _ h.node
  simp only [Bool.or_eq_true,beq_iff_eq,reset,stop,false_or] at shape
  have quiet (off : Tagged.allowed n.node.point "主人公死亡" ≠ true) :
      ∀ b ∈ slice s a ms, b.kind ≠ "主人公死亡" := by
    intro b mem kind
    have ok := (Tagged.receipt init.1 prev h mem
      (by unfold Read.kind at kind;rw [Action.relevant,kind];rfl)).1
    rw [kind] at ok;exact off ok
  rcases shape with (plain|death)|tail
  · have held {k : String} := exit_preserved (k:=k) init.1 prev act h plain
    exact ⟨mt (held (.inl rfl)).mpr none,
      quiet (by simpa using (Bool.and_eq_true_iff.mp plain).1),fun hit =>
      .inl ((held (.inr rfl)).mp hit)⟩
  · obtain ⟨before,safe,proof⟩ := committed init.1 prev act h death none
    refine ⟨before,fun b mem tag => safe (hero_record dec init prev act h mem tag),?_⟩
    intro fail
    rcases proof fail with old|⟨key,active⟩
    · exact .inl old
    by_cases old : demand s.now "失败"
    · exact .inl old
    simp only [onDeath,Bool.and_eq_true] at death
    exact .inr (requested h seat key active (sync init.1 prev h death.1.1.2) old)
  · obtain ⟨main,fail⟩ := trigger_write init.1 prev act h tail
    have before := mt main.mpr none
    have safe := tail_clear init.1 prev act h tail before
    refine ⟨before,fun b mem tag => safe (hero_record dec init prev act h mem tag),?_⟩
    intro added
    by_cases old : demand s.now "失败"
    · exact .inl old
    exact .inr ((trigger_iff init.1 prev h tail seat).mpr ⟨(fail.mp added).resolve_left old,safe,old⟩)

end Prior

end Joint.ModuleSupport.Delta
