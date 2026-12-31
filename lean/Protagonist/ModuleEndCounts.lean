import Protagonist.ModuleEndSides

/-! 正式 80 判定中的六条计数主线。尸体先滤“移除”，不对存活与尸体求并。
    WM.R1 的 1 密条件在各卡的希望截零之后分别判断。 -/
namespace Joint.ModuleSupport.Delta
open Rule Rule.Machine Rule.Space.Cost Rule.Space.Safety Rule.Progress Rule.Deal.Evidence
  Rule.Deal Rule.Casting SlotRelation CastStage Real Origin Origins
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

variable {a : String} {root u : State} {e : Section}
  {q : Query} {r : Seed} {g : Input} {d : Digits} {cap i : Nat}
  {env : Row} {raw : V} {old : List Message}

theorem AtEnd.loop_read (h : AtEnd root a e u env raw old)
    (dec : Decoded r g cap i d) (init : Start q (d.json r g) root) (k : String) :
    Rule.eval judgements (view 80 u) (keyed k) (f "loop") = .ok (.n e.start.post.cycle) := by
  rw [h.post]
  exact field_now ((window (by rfl)).trans (received_time init.1
    (Finale.initial_control init.1).1 h.reach h.seat (intact_origin dec init)).1)

theorem AtEnd.gone_count (h : AtEnd root a e u env raw old)
    (dec : Decoded r g cap i d) (init : Start q (d.json r g) root) (k : String) :
    Rule.eval judgements (view 80 u) (keyed k) Round.bodies.size =
      .ok (.n (e.start.post.dead.filter (e.start.post.zone · != "移除")).length) := by
  obtain ⟨_,read,perm⟩ := (h.board dec init).bodies (Position.reachable_position init.1 h.reach)
    judgements (keyed k)
  exact size_eval read perm

theorem AtEnd.mc1 (h : AtEnd root a e u env raw old)
    (dec : Decoded r g cap i d) (init : Start q (d.json r g) root) :
    RuleHit u "MC.R1" ↔ 3 ≤ e.start.post.meter := by
  refine Iff.trans ?_ decide_eq_true_iff
  exact hit_bool (x:=le (.n 3) Stock.meter) (by rw [literals];rfl)
    (enough ((h.board dec init).gauge_value _ _) 3)

theorem AtEnd.mc2 (h : AtEnd root a e u env raw old)
    (dec : Decoded r g cap i d) (init : Start q (d.json r g) root) :
    RuleHit u "MC.R2" ↔ e.start.post.meter ≤ 1 := by
  refine Iff.trans ?_ decide_eq_true_iff
  exact hit_bool (x:=le Stock.meter (.n 1)) (by rw [literals];rfl)
    (Death.eval_at_bin .le ((h.board dec init).gauge_value _ _) (nat_eval 1))

theorem AtEnd.wm1 (h : AtEnd root a e u env raw old)
    (dec : Decoded r g cap i d) (init : Start q (d.json r g) root) :
    RuleHit u "WM.R1" ↔ 5 ≤ e.start.post.living.countP (fun a => 1 ≤ e.start.post.localPlot a) := by
  have b := h.board dec init
  obtain ⟨xs,read,perm⟩ := b.people init h.reach live_80 (keyed "WM.R1")
  let hasPlot := fun a => decide (1 ≤ e.start.post.localPlot a)
  let seen := keep "条件卡" live cardT (le (.n 1) (Stock.localPlot (v "条件卡")))
  have kept : Rule.eval judgements (view 80 u) (keyed "WM.R1") seen =
      .ok (.many .seq cardT ((xs.filter hasPlot).map (V.key "卡"))) := by
    refine Origin.keep_eval (by decide) read ?_ (by intros;rfl)
    intro x mem vs
    have present := (b.sites.listed dec init h.reach).active (perm.subset mem)
    exact enough (b.local_plot (listed dec init present) (by decide) (by rw [v,eval.eq_2];rfl)) 1
  rw [List.countP_eq_length_filter]
  refine Iff.trans ?_ decide_eq_true_iff
  exact hit_bool (x:=le (.n 5) seen.size) (by rw [literals];rfl)
    (enough (size_eval kept (perm.filter hasPlot)) 5)

theorem AtEnd.wm3 (h : AtEnd root a e u env raw old)
    (dec : Decoded r g cap i d) (init : Start q (d.json r g) root) :
    RuleHit u "WM.R3" ↔
      e.start.post.meter ≤ (e.start.post.dead.filter (e.start.post.zone · != "移除")).length := by
  refine Iff.trans ?_ decide_eq_true_iff
  exact hit_bool (x:=le Stock.meter Round.bodies.size) (by rw [literals];rfl)
    (Death.eval_at_bin .le ((h.board dec init).gauge_value _ _) (h.gone_count dec init _))

theorem AtEnd.ahr4 (h : AtEnd root a e u env raw old)
    (dec : Decoded r g cap i d) (init : Start q (d.json r g) root) :
    RuleHit u "AHR.R4" ↔ e.start.post.meter % 2 = 0 := by
  have b := h.board dec init
  have eq := hit_bool (u:=u) (k:="AHR.R4") (x:=no inner)
    (b:=!(e.start.post.meter % 2 == 1)) (by rw [literals];rfl)
    (Death.eval_at_un .not (gauge_read b.full b.meter b.sync))
  rw [eq]
  simp
  omega

theorem AtEnd.ahr5 (h : AtEnd root a e u env raw old)
    (dec : Decoded r g cap i d) (init : Start q (d.json r g) root) :
    RuleHit u "AHR.R5" ↔
      e.start.post.cycle ≤ (e.start.post.dead.filter (e.start.post.zone · != "移除")).length ∨
      3 ≤ (e.start.post.dead.filter (e.start.post.zone · != "移除")).length := by
  have first : Rule.eval judgements (view 80 u) (keyed "AHR.R5") (le (f "loop") Round.bodies.size) =
      .ok (.b (decide (e.start.post.cycle ≤
        (e.start.post.dead.filter (e.start.post.zone · != "移除")).length))) :=
    Death.eval_at_bin .le (h.loop_read dec init _) (h.gone_count dec init _)
  have eq := hit_bool (by rw [literals];rfl)
    (or_eval first (enough (h.gone_count dec init _) 3))
  simpa only [Bool.or_eq_true,decide_eq_true_eq] using eq

end Joint.ModuleSupport.Delta
