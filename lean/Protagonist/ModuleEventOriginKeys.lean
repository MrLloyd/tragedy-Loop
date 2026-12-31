import Protagonist.ModuleEventLLMotion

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


/-! 把来源标志投到事件盘差。身份被改为杀人狂或丧尸时，
    原面不含三个死亡失败身份。都市的 LL.R2 修正必须先排除同批移位。 -/
open Delta Rule.Death
variable {p p' : Panel} {e : Section} {key actor note : String}

theorem plot_same {x y : Row} (old : Sites x p) (now : Sites y p')
    (levels : ∀ a k, p.count a k = p'.count a k)
    (aligned : ∀ a, p.live a = p'.live a ∧ p.zone a = p'.zone a) (rule z : String) :
    p.areaPlot rule z = p'.areaPlot rule z := by
  have perm : (p.atZone z).Perm (p'.atZone z) := by
    apply permuted ((old.placeKeys.filter _).filter _) ((now.placeKeys.filter _).filter _)
    intro a
    change a ∈ p.living.filter (p.zone · == z) ↔ a ∈ p'.living.filter (p'.zone · == z)
    rw [List.mem_filter,List.mem_filter,panel_active,panel_active,(aligned a).1,(aligned a).2]
  have sum (k) : ((p.atZone z).map (p.count · k)).sum = ((p'.atZone z).map (p'.count · k)).sum := by
    simp only [levels];exact sum_perm (perm.map _)
  rw [Panel.areaPlot,Panel.areaPlot,sum "绝",sum "希",levels]

theorem Before.dealt (before : Before root s t sel lbl en gate dest)
    (dec : Decoded r g cap i d) (init : Start q (d.json r g) root) (seat : a ∈ who) (k : String) :
    (exactScope r g d).dealt (Received t a) k (slot g d k) =
      (exactScope r g d).dealt (Received s a) k (slot g d k) := by
  have reach := Reach.extend before.prev before.actual.raw
  have mid := Supplies.reachable init.1 reach seat (intact_origin dec init)
  have y := (before.board dec init seat).sync
  have value {b : Panel} (h : Delta.Positive b) :
      (b.attached.lookup k).isSome = true ↔ 0 < (b.attached.lookup k).getD 0 := by
    cases val : b.attached.lookup k with
    | none => simp
    | some n =>
      have inList : (k,n) ∈ b.attached := by
        obtain ⟨l,u,eq,_⟩ := List.lookup_eq_some_iff.mp val
        simp [eq]
      exact iff_of_true rfl (h.2.positive _ inList)
  have same : ((Received t a).attached.lookup k).isSome = ((Received s a).attached.lookup k).isSome := by
    apply Bool.eq_iff_iff.mpr
    rw [value mid.positive,value y.positive,mid.attached,y.attached,Delta.hosts,Delta.hosts,
      Invariant.items,Invariant.items,before.unchanged "attached" (by decide)]
  have meter : (Received t a).meter = (Received s a).meter := by
    rw [y.meter,mid.meter,Delta.gauge,Delta.gauge,before.unchanged "meter" (by decide)]
  simp only [Scope.dealt,same,meter]

theorem key_dealt (c : Scope) (p : Panel) (x : Slot) (a : String) :
    deathKey c p (c.current p a x) = deathKey c p (c.dealt p a x) := by
  unfold Scope.current
  generalize c.dealt p a x = role
  by_cases eq : role = "关键人物" ∨ role = "不安定因子" ∨ role = "偏执狂"
  · rcases eq with rfl|rfl|rfl <;> simp
  · simp only [not_or] at eq
    dsimp only
    split
    · simp [deathKey,eq.1,eq.2.1,eq.2.2]
    · split <;> simp [deathKey,eq.1,eq.2.1,eq.2.2]

theorem Before.plot_at_death (before : Before root s t sel lbl en gate dest)
    (dec : Decoded r g cap i d) (init : Start q (d.json r g) root) (seat : a ∈ who)
    (act : ActualStep t u n l ms) (pt : n.node.point = 311)
    (head : Incident.From301 d root a e s)
    (line : d.ordered.lookup e.date = some (e.code,note,key,actor))
    (hit : k ∈ (Received u a).dead) (notYet : k ∉ (Received t a).dead) :
    (Received t a).areaPlot g.p.y "都市" = (Received s a).areaPlot g.p.y "都市" := by
  by_cases mode : g.p.y = "LL.R2"
  · have here := Sites.reachable init.1 (.extend before.prev before.actual.raw) seat (intact_origin dec init)
    have start := (before.board dec init seat).sites
    rcases ll_motion dec init before head line mode with still|none
    · exact plot_same here start (before.totals dec init seat) (before.aligned dec init seat still) _ _
    have endAt := Sites.reachable init.1 (.extend (.extend before.prev before.actual.raw) act.edge)
      seat (intact_origin dec init)
    apply False.elim
    apply notYet
    rw [here.dead,Invariant.items,before.unchanged "dead" (by decide)]
    exact dead_subset init before act pt none ((endAt.dead k).mp hit)
  · simp [Panel.areaPlot,mode,before.totals dec init seat]

theorem failure_origins (dec : Decoded r g cap i d) (init : Start q (d.json r g) root)
    (_reach : Reach Round.program root t) (seat : a ∈ who)
    (act : ActualStep t u n l ms) (pt : n.node.point = 311)
    (frame : Incident.Frame d root a e t n)
    (line : d.ordered.lookup e.date = some (e.code,note,key,actor)) :
    Fatal u ↔ ∃ k ∈ (Received u a).dead, k ∉ (Received t a).dead ∧
      deathKey (exactScope r g d) (Received t a) (deathFace r g d (Received t a) k) = true := by
  obtain ⟨s,sel,l,env,gate,dest,before,head⟩ := Incident.Frame.before311 frame init dec act pt
  obtain ⟨xs,table⟩ := origin_tables dec init seat before act pt
  rw [table.demand]
  refine exists_congr fun k => ?_
  rw [table.gone,and_assoc]
  refine and_congr_right (fun hit => and_congr_right (fun notYet => ?_))
  have same := before.plot_at_death dec init seat act pt head line hit notYet
  change deathKey _ (Received s a) ((exactScope r g d).current _ _ _) = true ↔ _
  rw [deathFace,key_dealt,key_dealt,before.dealt dec init seat]
  simp only [deathKey,show (exactScope r g d).plan.y = g.p.y from rfl,same]

end Joint.ModuleSupport.Origin.Track
