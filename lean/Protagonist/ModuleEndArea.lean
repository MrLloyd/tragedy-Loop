import Protagonist.ModuleBoardPayload
import Protagonist.ModuleEndPeople

/-! G9 命中版图阈值的五条主线读取 G10 正式实参。切换主线时用于
    计入 LL.R2 修正的仍是原 y 字段。 -/
namespace Joint.ModuleSupport.Delta
open Rule Rule.Machine Rule.Space.Cost Rule.Space.Safety Rule.Progress Rule.Deal.Evidence
  Rule.Deal Rule.Casting SlotRelation CastStage Real Origin Origins
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

variable {a : String} {root u : State} {e : Section}
  {q : Query} {r : Seed} {g : Input} {d : Digits} {cap i : Nat}
  {env : Row} {raw : V} {old : List Message}

theorem area_80 : LinkedPlot judgements :=
  ⟨⟨_,_,rfl,rfl,rfl⟩,⟨_,_,rfl,rfl,rfl⟩,⟨_,rfl⟩⟩

theorem access_80 (u : State) : AreaAccess u.now (view 80 u) :=
  ⟨window (by rfl),window (by rfl)⟩

theorem AtEnd.plot_read (h : AtEnd root a e u env raw old)
    (dec : Decoded r g cap i d) (init : Start q (d.json r g) root) (k : String) {z : String}
    (inside : z ∈ boardNames) :
    Rule.eval judgements (view 80 u) (keyed k) (Round.areaPlot (area z)) =
      .ok (.n (e.start.post.areaPlot g.p.y z)) :=
  (h.board dec init).area_plot dec init h.reach (access_80 u) area_80 inside
    (by rw [area,E.key,Rule.eval.eq_1];rfl)

theorem AtEnd.shrine (h : AtEnd root a e u env raw old)
    (dec : Decoded r g cap i d) (init : Start q (d.json r g) root) {k : String}
    (tag : k = "BTX.R4" ∨ k = "BTX+.R4" ∨ k = "MZ.R4") :
    RuleHit u k ↔ 2 ≤ e.start.post.areaPlot g.p.y "神社" := by
  refine Iff.trans ?_ decide_eq_true_iff
  refine hit_bool ?_ (enough (h.plot_read dec init k (z:="神社") (by decide)) 2)
  rcases tag with rfl|rfl|rfl <;> rw [literals] <;> rfl

theorem AtEnd.wm4 (h : AtEnd root a e u env raw old)
    (dec : Decoded r g cap i d) (init : Start q (d.json r g) root) :
    RuleHit u "WM.R4" ↔ e.start.post.meter ≤ e.start.post.areaPlot g.p.y "神社" := by
  refine Iff.trans ?_ decide_eq_true_iff
  exact hit_bool (x:=le Stock.meter (Round.areaPlot (area "神社"))) (by rw [literals];rfl)
    (Death.eval_at_bin .le ((h.board dec init).gauge_value _ _)
      (h.plot_read dec init _ (by decide)))

theorem AtEnd.mc5 (h : AtEnd root a e u env raw old)
    (dec : Decoded r g cap i d) (init : Start q (d.json r g) root) :
    RuleHit u "MC.R5" ↔ e.start.post.cycle - 1 ≤ e.start.post.areaPlot g.p.y "学校" := by
  have n : Rule.eval judgements (view 80 u) (keyed "MC.R5") (sub (f "loop") (.n 1)) =
      .ok (.n (e.start.post.cycle - 1)) :=
    Death.eval_at_bin .sub (h.loop_read dec init _) (nat_eval 1)
  refine Iff.trans ?_ decide_eq_true_iff
  exact hit_bool (x:=le (sub (f "loop") (.n 1)) (Round.areaPlot (area "学校")))
    (by rw [literals];rfl) (Death.eval_at_bin .le n (h.plot_read dec init _ (by decide)))

end Joint.ModuleSupport.Delta
