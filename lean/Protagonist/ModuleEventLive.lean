import Protagonist.ModuleEventUnhurt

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

/-! 将同一个 310 原盘、311 预写与提交后的实位和死亡域还原为该观察者所见。 -/

theorem active_subset {x y : Row} {p z : Panel}
    (one : Delta.Sites x p) (two : Delta.Sites y z)
    (sites : Plot.shown y = Plot.shown x)
    (dead : Invariant.items y "dead" ⊆ Invariant.items x "dead")
    (live : p.live k = true) : z.live k = true := by
  have same : z.places.lookup k = p.places.lookup k := by
    apply Option.ext
    intro v
    change z.places.lookup k = some v ↔ p.places.lookup k = some v
    rw [one.places,two.places,Plot.ShownAt,Plot.ShownAt,sites]
  simp [Panel.live,Panel.zone,same] at live ⊢
  refine ⟨fun hit => live.1 ?_,live.2⟩
  exact (one.dead _).mpr (dead ((two.dead _).mp hit))

theorem live_after (dec : Decoded r g cap i d) (init : Start q (d.json r g) root)
    (seat : a ∈ Delta.who) (before : Before root s t sel lbl en gate dest)
    (act : Delta.ActualStep t u n l ms) (pt : n.node.point = 311)
    (moves : t.now.lookup "moves" = some (.many .seq locT []))
    (death : t.now.lookup "deathRequests" = some (.many .bag Death.requestTy [])) :
    ∀ k, (Delta.Received s a).live k = true →
      (Delta.Received t a).live k = true ∧ (Delta.Received u a).live k = true := by
  have reach := Reach.extend before.prev before.actual.raw
  have b := before.board dec init seat
  have middle := Delta.Sites.reachable init.1 reach seat (Delta.intact_origin dec init)
  have last := Delta.Sites.reachable init.1 (.extend reach act.edge) seat (Delta.intact_origin dec init)
  obtain ⟨stable,none⟩ := no_shift dec init seat before act pt moves
  intro k alive
  refine ⟨active_subset b.sites middle ?_ ?_ alive,
    active_subset b.sites last ?_ (dead_subset init before act pt death) alive⟩
  · rw [b.shown,Plot.shown,Invariant.items,Invariant.items,Invariant.items,
      before.no_partial moves,before.unchanged "loc" (by decide)]
    rfl
  · rw [Invariant.items,Invariant.items,before.unchanged "dead" (by decide)]
    exact fun _ m => m
  · rw [b.shown,Plot.shown,Invariant.items,Invariant.items,Invariant.items,none,stable]
    rfl

end Joint.ModuleSupport.Origin.Track
