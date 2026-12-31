import Protagonist.ModuleIncidentBlocked

/-! 按真实 301 至任一 310 的路径归纳，固定效果段的实位和计数等于公告左盘，临时显示与结算均需覆盖。 -/
namespace Joint.ModuleSupport.Origin.Incident
open Rule Rule.Machine Rule.Space Rule.Space.Cost Rule.Space.Safety Rule.Progress Rule.Round
  Rule.Casting Rule.Deal Rule.Deal.Evidence Rule.Event.Evidence Delta CastStage SlotRelation
set_option maxRecDepth 24000
set_option maxHeartbeats 2700000
variable {j : Lean.Json} {root s t u x : State} {a : String} {n : Normal} {l : Label}
  {ms : List Message} {env : Row} {mid post : Snapshot} {raw wire : V}
  {old : List Message} {lib : Library} {snap : Snapshot} {pre tail middle late : List Read}
  {e : Section} {r : Read} {z : Seed} {g : Input} {d : Digits} {cap i : Nat}
  {q : Query} {v : Joint.View} {note key actor : String}

open Rule.Source Rule.Agree
variable {b : V} {gate : E} {dest : Exit} {zone : String}

def Aligned (p p' : Panel) := (∀ x, p.zone x = p'.zone x) ∧ ∀ x k, p.count x k = p'.count x k

theorem Aligned.trans {p p' p'' : Panel} (h : Aligned p p') (k : Aligned p' p'') :
    Aligned p p'' :=
  ⟨fun x => (h.1 x).trans (k.1 x),fun x j => (h.2 x j).trans (k.2 x j)⟩

theorem align_step (dec : Decoded z g cap i d) (init : Start q (d.json z g) root)
    (seat : a ∈ who) (k : Keyed d e key) (f : Frame d root a e s n)
    (reach : Reach program root s) (act : ActualStep s u n l ms)
    (before : n.node.point ≠ 317) :
    Aligned (Received u a) (Received s a) := by
  have good : EqualStock s u := by
    by_cases pt : n.node.point = 311
    · obtain ⟨_,_,_,_,_,_,prior,frame⟩ := f.before311 init dec act pt
      exact ((simple_state prior init dec frame k).after init.1 reach act pt).1
    have point := f.point init.1 (intact_origin dec init) act
    rcases (Track.except_batch init.1 reach act point pt).2 with same|⟨pulse,_⟩
    · exact same_stock init.1 reach same
    exact False.elim (not_triggered dec init k f act (.inl (pulse.resolve_right before)))
  have safe := intact_origin dec init
  have endAt := Reach.extend reach act.edge
  constructor
  · intro name
    have aligned : (Received u a).places.lookup name = (Received s a).places.lookup name := by
      apply Option.ext
      intro area
      change (Received u a).places.lookup name = some area ↔ (Received s a).places.lookup name = some area
      rw [(Sites.reachable init.1 endAt seat safe).places,(Sites.reachable init.1 reach seat safe).places,
        Plot.ShownAt,Plot.ShownAt,same_sites dec init seat k f reach act]
    rw [Panel.zone,Panel.zone,aligned]
  obtain ⟨xs,ys,get,read,perm⟩ := good
  intro name token
  rw [(Supplies.reachable init.1 endAt seat safe).count _ _ _ read,
    (Supplies.reachable init.1 reach seat safe).count _ _ _ get,equal_measure perm]

theorem anchored (dec : Decoded z g cap i d) (init : Start q (d.json z g) root)
    (seat : a ∈ who) (k : Keyed d e key)
    (before : Track.Before root s t n l env gate dest) (f : From301 d root a e s) :
    Aligned (Received s a) e.start.prior := by
  apply f.before (P:=fun x => Aligned (Received x a) e.start.prior) init dec
    before.actual.pc before.chosen
  · intro s u n l ms env mid raw old post wire h
    rw [h.prior]
    exact align_step dec init seat k (.inl h.point) h.pre
      (n:=n) (l:=l) (ms:=ms) ⟨h.norm,h.legal,h.edge,h.sent⟩ (by rw [h.point];decide)
  intro s u n l ms pre reach act pt _ _ ih
  have early : n.node.point ≠ 317 := fun eq => (by decide : 317 ∉ ([302,310,311,312,313,314] : List Nat))
    (eq ▸ pt)
  exact (align_step dec init seat k (.inr pre) reach act early).trans ih

end Joint.ModuleSupport.Origin.Incident
