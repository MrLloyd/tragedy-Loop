import Protagonist.ModuleEventDeathSet
import Protagonist.ModuleEventNear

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

/-! 从 311 的真实执行步同时取回死亡和耗护，并将投入防护判定的盘面与
    收件者的前盘对齐。临时展示只会改变坐标，活卡条件分开传入。 -/
open Rule.Death Delta
variable {b : FrozenInput} {ps ds gs : List V} {amount : Nat}
  {p p' : Panel}

structure SettledBatch (b : FrozenInput) (ps : List V) (amount : Nat) (p p' : Panel) : Prop where
  near : Adjacent b ps
  died : ∀ k ∈ p.living, k ∈ p'.dead ↔
    k ∈ b.places.map Prod.fst ∧ kills b ps amount k = true
  paid : ∀ k ∈ p.living, p'.count k "护" = p.count k "护" -
    (b.places.map Prod.fst).count k * (inflicted b amount k).1

theorem settled_batch (dec : Decoded r g cap i d) (init : Start q (d.json r g) root)
    (seat : a ∈ Delta.who) (before : Before root s t sel lbl en gate dest)
    (act : Delta.ActualStep t u n l ms) (pt : n.node.point = 311) :
    ∃ b ps amount, Defenses r g d (Received s a) b ∧
      t.now.lookup "deathRequests" = some (requestBag b.requests) ∧
      SettledBatch b ps amount (Received t a) (Received u a) := by
  have reach := Reach.extend before.prev before.actual.raw
  have later := Reach.extend reach act.edge
  have intact := intact_origin dec init
  have here := Sites.reachable init.1 reach seat intact
  have there := Sites.reachable init.1 later seat intact
  obtain ⟨_,_,_,_,_,_,h⟩ := from_step init.1 reach act.norm act.lab act.sent
  obtain ⟨b,ps,amount,out,safe,req,co,ok,stored,run⟩ := submitted dec init seat before h pt
  have all := ok
  obtain ⟨ds,gs,hero,rfl,each⟩ := ok
  have member := (before.board dec init seat).sites.listed dec init before.prev
  obtain ⟨xs,rfl,names⟩ := spenders safe (fun x m => listed dec init (member.active m))
    all (typed_costs init before h stored)
  have result := guard_balance dec init before h pt act.ran (Supplies.reachable init.1 reach seat intact)
    (Supplies.reachable init.1 later seat intact) (paid_rows names run)
  refine ⟨b,ps,amount,safe,req,co,?_,?_⟩
  · intro k mem
    have alive := (List.mem_filter.mp mem).2
    have prior : k ∉ (Received t a).dead := by
      simp [Panel.live] at alive
      exact alive.1
    exact (newly_dead init before act pt h stored here there prior).trans (each k).1
  · intro k mem
    rw [result k (listed dec init ((here.listed dec init reach).active mem)),(each k).2]

theorem Before.totals (before : Before root s t sel lbl en gate dest)
    (dec : Decoded r g cap i d) (init : Start q (d.json r g) root) (seat : a ∈ who)
    (k x : String) : (Received t a).count k x = (Received s a).count k x := by
  have mid := Supplies.reachable init.1 (.extend before.prev before.actual.raw) seat (intact_origin dec init)
  have start := before.board dec init seat
  obtain ⟨_,val,_⟩ := start.stock
  rw [start.sync.count _ _ _ val,mid.count _ _ _ ((before.unchanged "tokens" (by decide)).trans val)]

theorem Before.same_immune (before : Before root s t sel lbl en gate dest)
    (dec : Decoded r g cap i d) (init : Start q (d.json r g) root) (seat : a ∈ who)
    (live : k ∈ (Received s a).living) (still : k ∈ (Received t a).living) :
    immuneAt r g d (Received t a) k = immuneAt r g d (Received s a) k := by
  have reach := Reach.extend before.prev before.actual.raw
  have mid := Supplies.reachable init.1 reach seat (intact_origin dec init)
  have start := before.board dec init seat
  have y := start.sync
  have value {s : Panel} (h : Delta.Positive s) :
      (s.attached.lookup k).isSome = true ↔ 0 < (s.attached.lookup k).getD 0 := by
    cases val : s.attached.lookup k with
    | none => simp
    | some n =>
      have inList : (k,n) ∈ s.attached := by
        obtain ⟨l,u,eq,_⟩ := List.lookup_eq_some_iff.mp val
        simp [eq]
      exact iff_of_true rfl (h.2.positive _ inList)
  have same : ((Received t a).attached.lookup k).isSome = ((Received s a).attached.lookup k).isSome := by
    apply Bool.eq_iff_iff.mpr
    rw [value mid.positive,value y.positive,mid.attached,y.attached,Delta.hosts,Delta.hosts,
      Invariant.items,Invariant.items,before.unchanged "attached" (by decide)]
  have meter : (Received t a).meter = (Received s a).meter := by
    rw [y.meter,mid.meter,Delta.gauge,Delta.gauge,before.unchanged "meter" (by decide)]
  have eq : (Received t a).variety k = (Received s a).variety k := by
    rw [Real.number_varieties (Ledger.reachable_stock init.1 reach) mid,Real.number_varieties start.stock y]
    simp only [before.totals dec init seat]
  have old := (List.mem_filter.mp live).2
  have now := (List.mem_filter.mp still).2
  have d₁ := (Bool.and_eq_true_iff.mp old).1
  have d₂ := (Bool.and_eq_true_iff.mp now).1
  simp only [Bool.not_eq_true'] at d₁ d₂
  simp only [immuneAt,Scope.immune,Scope.current,Scope.dealt,meter,same,eq,Panel.uneasy,
    before.totals dec init seat,old,now,d₁,d₂]

end Joint.ModuleSupport.Origin.Track
