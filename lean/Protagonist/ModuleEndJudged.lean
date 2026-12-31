import Protagonist.ModuleEndRoles

/-! 将同一 G9 求值进一步分成实读的轮内主线、固定副线和亡者。
    主线保留 roundRule 的实际选值，待与该轮复原时的计量槽关联。 -/
namespace Joint.ModuleSupport.Delta
open Rule Rule.Machine Rule.Space.Cost Rule.Space.Safety Rule.Progress Rule.Deal.Evidence
  Rule.Deal Rule.Casting SlotRelation CastStage Real Origin Origins
set_option maxRecDepth 21000
set_option maxHeartbeats 1500000

variable {a : String} {root u : State} {e : Section}
  {q : Query} {r : Seed} {g : Input} {d : Digits} {cap i : Nat}
  {env : Row} {raw : V} {old : List Message} {out : V}

def ActiveY (s : State) (y : String) :=
  eval judgements (view 80 s) unitEnv yHere = .ok (.key "规则" y)

def RuleHit (s : State) (k : String) :=
  eval judgements (view 80 s) (("判定项",.key "规则" k)::unitEnv) judged = .ok (.b true)

theorem AtEnd.chosen (h : AtEnd root a e u env raw old)
    (dec : Decoded r g cap i d) (init : Start q (d.json r g) root) :
    ∃ y, ActiveY u y ∧ Rule.eval judgements (view 80 u) unitEnv selectedHere =
      .ok (.many .seq ruleT ((y :: g.p.x).map (V.key "规则"))) := by
  have board := h.board dec init
  obtain ⟨current,get,typed⟩ := board.full "roundRule" _ rfl
  have read : (view 80 u).now.lookup "roundRule" = some current := (window (by rfl)).trans get
  have picked : ∃ y, ActiveY u y := by
    unfold ActiveY yHere
    rw [Casting.get,Death.eval_at_bin _ (field_now read) (field_now board.main)]
    rcases typed_opt typed with rfl|⟨_,rfl,ty⟩
    · exact ⟨_,rfl⟩
    · obtain ⟨y,rfl⟩ := typed_key ty
      exact ⟨_,rfl⟩
  obtain ⟨y,active⟩ := picked
  refine ⟨y,active,?_⟩
  unfold ActiveY at active
  rw [selectedHere,Flow.grantOne,E.cat,E.one,Rule.eval.eq_5,Rule.eval.eq_4,active,field_now board.extra]
  rfl

theorem AtEnd.causes (h : AtEnd root a e u env raw old)
    (dec : Decoded r g cap i d) (init : Start q (d.json r g) root) :
    ∃ y, ActiveY u y ∧
      (hasCause u env ↔ (∃ k ∈ y :: g.p.x, RuleHit u k) ∨
        Selected (anyGone (exactScope r g d) e.start.post)) := by
  obtain ⟨y,active,rows⟩ := h.chosen dec init
  obtain ⟨_,run,iff⟩ := h.reason_run
  obtain ⟨_,_,selected,other,eq⟩ := rule_pair run
  refine ⟨y,active,?_⟩
  rw [iff,eq,h.gone_causes dec init other]
  refine or_congr ?_ Iff.rfl
  constructor
  · rintro ⟨x,m⟩
    obtain ⟨mem,test⟩ := (kept rows rule_free selected).mp m
    obtain ⟨k,inside,rfl⟩ := List.mem_map.mp mem
    exact ⟨_,inside,test⟩
  · rintro ⟨k,m,hit⟩
    exact ⟨_,(kept rows rule_free selected).mpr ⟨List.mem_map_of_mem m,hit⟩⟩

end Joint.ModuleSupport.Delta
