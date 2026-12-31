import Protagonist.ModuleEndWmDeath

/-! WM 下绝不会因 MC 的轮初或真实事件入口、AHR 的九日槽而增槽。
    决战准备另写零，和本轮标志没有新贡献。 -/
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


namespace Rising
open Rule.Agree Rule.Source Rule.Event.Evidence
open Rule.Space
variable {mid post : Snapshot} {wire : V} {j : Lean.Json}
  {num cycle : Nat} {title : String} {rs : List Read}
  {lib : Library} {snap : Snapshot} {v1 v2 : V} {expr : E} {val : V}

open Rule.Friendly Rule.Round


def opening := E.cond mcBegin (Dusk.up (.n 1)) (f "meter")
def occurrence := E.cond Event.gainAtEntry (Dusk.up Event.introGain) (f "meter")
def excepted (n : Node) := stableField n "raises" &&
  (containsWrite n.effect.patch "meter" occurrence || containsWrite n.effect.patch "meter" Dusk.entryMeter ||
    containsWrite n.effect.patch "meter" (Casting.expr "G5.初槽"))
def forms (n : Node) := n.key == "复原" || (stableField n "meter" && stableField n "raises") ||
  (needed.all (Rule.Source.prior n) &&
    (excepted n || write2 n opening (added mcBegin) || friendly n || at311 n || at509 n || diverCase n))


theorem all_steps : program.nodes.all forms = true := by decide +kernel

theorem no_gain (h : FromStep s n l ms env mid raw old post wire) (ran : execute program s n l = .ok t)
    (seen : Reads s (Rule.Source.view mid)) (shape : excepted n.node) : Edge s t := by
  simp only [excepted,Bool.and_eq_true,Bool.or_eq_true] at shape
  have le : gauge t.now ≤ gauge s.now := by
    rcases shape.2 with (occur|nine)|duel
    · obtain ⟨_,read,out⟩ := patch_at h ran (containsWrite_mem occur)
      rcases or_cond read with ⟨gain,_⟩|⟨_,idle⟩
      · have mode := (checked_both gain).2
        rw [seen.test] at mode;simp at mode
      · rw [field_now seen.amount] at idle;cases idle
        rw [gauge,out];exact Nat.le_refl _
    · obtain ⟨_,read,out⟩ := patch_at h ran (containsWrite_mem nine)
      rcases or_cond read with ⟨gain,_⟩|⟨_,idle⟩
      · have mode := (checked_both gain).1
        rw [seen.test] at mode;simp at mode
      · rw [field_now seen.amount] at idle;cases idle
        rw [gauge,out];exact Nat.le_refl _
    · obtain ⟨_,read,out⟩ := patch_at h ran (containsWrite_mem duel)
      have link : Linked program.library "G5.初槽" "_单位" initialMeter := ⟨_,_,rfl,rfl,rfl⟩
      rw [unit_call link] at read
      rw [gauge,out,Friendly.Evidence.Meter.initial seen.wm read];exact Nat.zero_le _
  have stable : flagged t = flagged s := by rw [flagged,flagged,kept_field ran shape.1]
  simp [Edge,stable,Nat.not_lt_of_le le]

theorem open_round (h : FromStep s n l ms env mid raw old post wire) (ran : execute program s n l = .ok t)
    (seen : Reads s (Rule.Source.view mid)) (shape : write2 n.node opening (added mcBegin))
    (field : (Rule.Source.view mid).now.lookup "x" = some (.many .seq ruleT (g.p.x.map (V.key "规则"))))
    (sides : Sides r.m g.p) (wm : r.m = "WM") : Edge s t := by
  have forbidden : g.p.x.contains "MC.R12" = false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    have impossible := (Verdict.check (sides.other _ (List.contains_iff_mem.mp yes))).2.2 rfl
    rw [wm] at impossible;contradiction
  have off : eval program.library (Rule.Source.view mid) env mcBegin = .ok (.b false) := by
    rw [mcBegin,every,List.foldr_cons,both,Death.eval_cond (owns_value field _),forbidden,if_neg (by decide),
      E.b,eval.eq_1];rfl
  have meter : eval program.library (Rule.Source.view mid) env opening = .ok (.just (.n (gauge s.now))) := by
    rw [opening,Death.eval_cond off,if_neg (by decide)]
    exact field_now seen.amount
  exact recorded h ran shape meter (or_eval (field_now seen.history) off) (by simp)

theorem regular (dec : Decoded r g cap i d) (init : Start q (d.json r g) root)
    (prev : Reach program root s) (wm : r.m = "WM") (act : ActualStep s t n l ms)
    (reset : n.node.key ≠ "复原") : Edge s t := by
  obtain ⟨_,_,_,_,_,_,h⟩ := from_step init.1 prev act.norm act.lab act.sent
  have shape := List.all_eq_true.mp all_steps _ h.node
  simp only [forms,Bool.or_eq_true,beq_iff_eq,reset,false_or,Bool.and_eq_true] at shape
  rcases shape with ⟨meter,flag⟩|⟨access,which⟩
  · have stable : flagged t = flagged s := by rw [flagged,flagged,kept_field act.ran flag]
    have same : gauge t.now = gauge s.now := by rw [gauge,gauge,kept_field act.ran meter]
    simp [Edge,stable,same]
  obtain ⟨seen,field⟩ := reads dec init prev wm h access
  obtain ⟨_,_,installed⟩ := h.before
  have full := install_complete (Invariant.reachable_layout init.1 prev).1 installed
  rcases which with ((((idle|opening)|friendly)|event)|force)|death
  · exact no_gain h act.ran seen idle
  · exact open_round (r:=r) (g:=g) h act.ran seen opening field (sides_actual dec init) wm
  · exact active h act.ran seen friendly
  · exact event_update h act.ran seen full event
  · exact forced_update h act.ran seen full force
  · exact death_update h act.ran seen full death

end Rising

end Joint.ModuleSupport.Delta
