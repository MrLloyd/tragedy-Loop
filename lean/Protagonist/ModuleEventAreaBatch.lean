import Protagonist.ModuleEventAreaFold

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

/-! 每条已收盘差若新增死亡或耗护，真实的当批请求袋非空。
    包括只有耗护、没有死亡的情况。 -/
open Rule.Space Rule.Death Delta
variable {p : Panel} {item : Item} {z : String} {vs ws : List V} {u₁ u₂ : Nat}
    {xs ov : List Death.Coord}

variable {e : Section} {key actor note : String} {j : Nat} {x : V}
variable {row : Read} {v : Joint.View}

theorem batch_not_empty (dec : Decoded r g cap i d) (init : Start q (d.json r g) root)
    (seat : a ∈ who) (before : Before root s t sel lbl en gate dest)
    (act : ActualStep t u n l ms) (pt : n.node.point = 311)
    (pre : row.prior = Received t a) (afterP : row.post = Received u a)
    (hit : InBatch e row) : t.now.lookup "deathRequests" ≠ some noRequests := by
  intro empty
  have reach := Reach.extend before.prev before.actual.raw
  have later := Reach.extend reach act.edge
  have safe := intact_origin dec init
  have x := hit.2
  simp only [Read.spent,Read.hasDeath,Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true,
    beq_iff_eq,decide_eq_true_eq,pre,afterP] at x
  rcases x with ⟨k,pos,dead⟩|⟨⟨⟨k,kind⟩,m⟩,pos,rfl,cost⟩
  · rw [(Sites.reachable init.1 later seat safe).dead] at pos
    have mem := dead_subset init before act pt empty pos
    have prev : k ∈ (Received t a).dead := by
      rw [(Sites.reachable init.1 reach seat safe).dead,Invariant.items,before.unchanged "dead" (by decide)]
      exact mem
    simp [prev] at dead
  have first := Supplies.reachable init.1 reach seat safe
  have second := Supplies.reachable init.1 later seat safe
  obtain ⟨name,_,eq⟩ := counter_card init.1 reach first pos (by decide)
  obtain ⟨_,_,_,_,_,_,h⟩ := from_step init.1 reach act.norm act.lab act.sent
  obtain ⟨_,_,_,_,_,_,_,_,_,run⟩ := submitted dec init seat before h pt
  have lookup : (Source.view (snapshot t)).now.lookup "deathRequests" = some noRequests :=
    (visible_lookup (t:=Death.bagTy) (by decide +kernel) _).trans empty
  obtain ⟨_,rfl⟩ := unhurt lookup run
  have zero := guard_balance dec init before h pt act.ran first second
    (paid_rows (xs:=[]) (by simp) run) k name
  simp [zero,eq] at cost

theorem area_needed (dec : Decoded r g cap i d) (init : Start q (d.json r g) root)
    (loaded : ∃ p, Make.loadSlots r.m p = .ok g.p)
    (reach : Reach Round.program root t) (mem : e ∈ (observed t q v).events)
    (line : d.ordered.lookup e.date = some (e.code,note,key,actor))
    (area : (Item.mk key actor).area?.isSome = true)
    (hit : InBatch e row) :
    1 ≤ row.prior.areaPlot g.p.y ((Item.mk key actor).area?.getD "") := by
  obtain ⟨z,eq⟩ := Option.isSome_iff_exists.mp area
  obtain ⟨_,_,_,_,_,_,_,_,_,seat,_⟩ := Incident.rewind init dec reach mem hit.1
  obtain ⟨s,u,n,l,ms,_,act,pre,afterP,pt,frame⟩ := paid311 init dec reach mem hit
  obtain ⟨w,_,_,_,_,_,before,f⟩ := frame.before311 init dec act pt
  obtain ⟨moves,_,ys,_,read,h⟩ := real_area dec init loaded seat before f line eq
  have nonempty : ys ≠ [] := by
    intro nil;subst ys
    exact batch_not_empty dec init seat before act pt pre afterP hit read
  rw [pre,eq,area_alignment dec init seat before moves]
  exact (h.nonempty nonempty).2

end Joint.ModuleSupport.Origin.Track
