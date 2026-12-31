import Protagonist.ModuleEventAreaKey
import Protagonist.ModuleIncidentDeaths
import Protagonist.ModulePlacedDeathActual

namespace Joint.ModuleSupport.Origin.Track
open Rule Rule.Agree Rule.Space.Cost Rule.Space.Safety Rule.Machine
  Rule.Deal Rule.Deal.Evidence SlotRelation CastStage Real Rule.Source Rule.Progress
open Rule.Casting hiding card
set_option maxRecDepth 26000
set_option maxHeartbeats 2400000

variable {q : Query} {r : Seed} {g : Input} {d : Digits} {cap i : Nat}
    {root s u t : State} {n sel : Normal} {l lbl : Label} {ms : List Message}
    {env en : Row} {mid post : Snapshot} {raw wire : V} {old : List Message}
    {lib : Library} {snap : Snapshot} {out input : V} {a k : String}
    {gate : E} {dest : Machine.Exit}


/-! 死亡行按 311 预写前的真位置和同一个死亡集合逐项计算。
    触发守卫和 G3 的来源列调用点不同，二者分别使用自己的库和实参。 -/
open Delta Delta.KeyDeath Rule.Death
variable {p : Panel} {xs : List String} {arg : E}

def deathFace (r : Seed) (g : Input) (d : Digits) (p : Panel) (k : String) :=
  (exactScope r g d).current p k (slot g d k)

def person (r : Seed) (g : Input) (d : Digits) (p : Panel) (k : String) : KeyDeath.Person :=
  let role := deathFace r g d p k
  (k,role,deathKey (exactScope r g d) p role,
    role == "深潜者" || (role == "无面者" && 2 ≤ p.meter))

def originsLib := after Round.program.library "G3.死亡来源"

theorem both_plots : LinkedPlot originsLib ∧ LinkedPlot Incident.afterTrigger :=
  ⟨⟨⟨_,_,rfl,rfl,rfl⟩,⟨_,_,rfl,rfl,rfl⟩,_,rfl⟩,
   ⟨⟨_,_,rfl,rfl,rfl⟩,⟨_,_,rfl,rfl,rfl⟩,_,rfl⟩⟩

theorem word_test {term : E} (read : eval lib snap env term = .ok (.key "身份" k)) (z : String) :
    eval lib snap env (term.eq (role z)) = .ok (.b (k == z)) := by
  have tag : eval lib snap env (role z) = .ok (.key "身份" z) := by rw [role,E.key,eval.eq_1];rfl
  rw [E.eq,eval_at_bin _ read tag]
  simp only [Binary.apply,Except.ok.injEq,V.b.injEq]
  apply Bool.eq_iff_iff.mpr
  simp

theorem death_table (dec : Decoded r g cap i d) (init : Start q (d.json r g) root)
    (reach : Reach Round.program root s)
    (current : Reach Round.program root t)
    (b : Board r g d s.now p snap) (access : AreaAccess t.now snap)
    (links : LinkedPlot lib)
    (read : eval lib snap env arg = .ok (.many .seq cardT (xs.map cardV)))
    (valid : ∀ k ∈ xs, Real.host k ∈ g.names) :
    eval lib snap env (Death.originsFor arg) =
      .ok (.many .seq Death.originT (xs.map (fun k => orig (person r g d p k)))) := by
  unfold Death.originsFor
  apply collect_eval read
  intro k mem prev
  let value := deathFace r g d p k
  let args := ("本批死者",cardV k)::("累计." ++ "本批死者",prev)::env
  let args' := ("死亡身份",V.key "身份" value)::args
  have who : eval lib snap args (v "本批死者") = .ok (cardV k) := by rw [v,eval.eq_2];rfl
  have roleAt : eval lib snap args (Deal.current (v "本批死者")) = .ok (.key "身份" value) :=
    b.current (valid k mem) (listed dec init (valid k mem)) who
  have same : eval lib snap args' (v "本批死者") = .ok (cardV k) := by rw [v,eval.eq_2];rfl
  have now : eval lib snap args' (v "死亡身份") = .ok (.key "身份" value) := by rw [v,eval.eq_2];rfl
  have city : eval lib snap args' (Death.areaPlot (Deal.area "都市")) =
      .ok (.n (p.areaPlot g.p.y "都市")) :=
    b.area_plot_at dec init reach current access links (by decide) (by rw [Deal.area,E.key,eval.eq_1];rfl)
  have other : eval lib snap args' (.b false) = .ok (.b false) := by rw [E.b,eval.eq_1];rfl
  have key := or_eval (word_test now "关键人物") (or_eval
    (and_eval (word_test now "不安定因子") (enough city 2))
    (or_eval (and_eval (word_test now "偏执狂") (b.owns "WM.R10")) other))
  have diver := or_eval (word_test now "深潜者")
    (and_eval (word_test now "无面者") (enough (b.gauge_value lib args') 2))
  rw [eval.eq_7,roleAt]
  simp only [Bool.or_false,← Bool.or_assoc] at key
  exact eval_at_bin .pair same (eval_at_bin .pair now (eval_at_bin .pair key diver))

end Joint.ModuleSupport.Origin.Track
