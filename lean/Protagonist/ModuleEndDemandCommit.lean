import Protagonist.ModuleEndDemandWrite

/-! 正式死亡提交的反向读法。没有主死要求推出旧盘无主死、中盘
    主死位假。若旧无失败而提交后已有，唯一新增来源为 108 的主动失败。 -/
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


theorem recorded_loss (sys : system s snap)
    (run : eval lib snap env (Round.recordLoss (.b true)) = .ok val)
    (put : t.now.lookup "demands" = some val) (absent : ¬demand t.now "主人公死亡") :
    ¬demand s.now "主人公死亡" := by
  obtain ⟨same,xs,old⟩ := sys
  rw [Round.recordLoss,Death.eval_cond true_eval,if_pos rfl,Casting.unique,eval.eq_4,eval.eq_4,
    E.cat,eval.eq_5,field_now (same.trans old),Flow.grantOne,E.one,eval.eq_4,Round.failure,txt,
    E.key,eval.eq_1] at run
  cases run
  simp only [demand,Invariant.items,put,V.pack,arrange,Space.mem_uniq,
    (List.mergeSort_perm _ _).mem_iff] at absent
  exact fun hit => absent (List.mem_cons_of_mem _ (by simpa [demand,Invariant.items,old] using hit))

theorem committed (init : Flow.beginGame Round.program Round.extra j = .ok root)
    (prev : Reach Round.program root s) (act : ActualStep s t n l ms)
    (h : FromStep s n l ms env mid raw old post wire) (node : onDeath n.node = true)
    (none : ¬demand t.now "主人公死亡") :
    ¬demand s.now "主人公死亡" ∧ ¬danger (Rule.Source.view mid) ∧
      (demand t.now "失败" → demand s.now "失败" ∨
        n.node.key = "任意提交" ∧ (Rule.Source.view mid).now.lookup "askFailure" = some (.b true)) := by
  obtain ⟨_,_,_,leg⟩ := act.transit init prev
  simp only [onDeath,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at node
  have sys := sync init prev h node.1.1.2
  have directCase {val} (run : eval Round.program.library (Rule.Source.view mid) env
        (Casting.expr "G3.要求") = .ok val) (put : t.now.lookup "demands" = some val) :=
    master_write sys run put none
  rcases node.2 with usual|⟨⟨⟨key,pre⟩,write⟩,special⟩
  · obtain ⟨_,run,put⟩ := patch_at h act.ran (containsWrite_mem usual)
    obtain ⟨old,safe,fail⟩ := directCase run put
    exact ⟨old,safe,fun hit => .inl (fail hit)⟩
  obtain ⟨_,run,put⟩ := patch_at h act.ran (containsWrite_mem special)
  rcases or_cond run with ⟨askedOn,record⟩|⟨_,req⟩
  · have askedValue : (Rule.Source.view mid).now.lookup "askFailure" = some (.b true) := by
      rw [f,eval.eq_3,readAt] at askedOn
      exact need_hit askedOn
    refine ⟨recorded_loss sys record put none,?_,fun _ => .inr ⟨key,askedValue⟩⟩
    have active : s.now.lookup "askFailure" = some (.b true) := by
      rw [Rule.Source.view,restrict,visible_lookup
        (show Rule.grant Round.program.schema 310 .now "askFailure" = some .bit by rfl),h.frame pre] at askedValue
      exact askedValue
    have empty := action_requested init prev (leg.pc.trans (congrArg pcAt key)) active
    obtain ⟨_,read,held⟩ := h.pre_read write
    obtain ⟨x,y,eq⟩ := no_frozen_hero
      ((visible_lookup (show Rule.grant Round.program.schema 310 .now "deathRequests" =
        some Death.bagTy by rfl) _).trans empty) read
    rintro ⟨a,b,found⟩
    rw [Rule.Source.view,restrict,visible_lookup (show Rule.grant Round.program.schema 310
      .now "frozenDeath" = some Death.changesTy by rfl),held,eq] at found
    cases found
  · obtain ⟨old,safe,fail⟩ := directCase req put
    exact ⟨old,safe,fun hit => .inl (fail hit)⟩

theorem frozen_commit (init : Flow.beginGame Round.program Round.extra j = .ok root)
    (prev : Reach Round.program root s) (act : ActualStep s t n l ms)
    (node : onDeath n.node = true) (none : ¬demand t.now "主人公死亡") :
    ¬danger (snapshot t) := by
  obtain ⟨_,mid,_,_,_,_,h⟩ := from_step init prev act.norm act.lab act.sent
  have safe := (committed init prev act h node none).2.1
  obtain ⟨_,read,put⟩ := h.after
  have same : t.now.lookup "frozenDeath" = mid.now.lookup "frozenDeath" := by
    rw [h.recorded act.ran]
    exact (install_frame put).2.2 "frozenDeath" (.inl (by
      rw [writes_names read]
      exact fun mem => by
        have check := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp node).1).2
        rw [List.contains_iff_mem.mpr mem] at check;contradiction))
  rintro ⟨x,y,eq⟩
  exact safe ⟨x,y,(visible_lookup (t:=Death.changesTy) (by rfl) _).trans (same.symm.trans eq)⟩

end Prior

end Joint.ModuleSupport.Delta
