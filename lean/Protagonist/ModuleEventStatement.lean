import Protagonist.ModuleEventBasis

/-! 311 真实自白的身份读面。由 F1 主副线来源排除跨模组身份替换，
    保留 MZ.R1 的附着和忍者替名的活卡前提。 -/
namespace Joint.ModuleSupport.Origin.Track
open Rule Rule.Agree Rule.Space.Cost Rule.Space.Safety Rule.Machine
  Rule.Deal Rule.Deal.Evidence Rule.Event Rule.Event.Evidence SlotRelation CastStage Real
open Rule.Casting hiding card
set_option maxRecDepth 16000
set_option maxHeartbeats 2400000

variable {q : Query} {r : Seed} {g : Input} {d : Digits} {cap i : Nat}
    {root s u t : State} {n : Normal} {l : Label} {ms : List Message}
    {env : Row} {mid post : Snapshot} {raw wire : V} {old : List Message}
    {lib : Library} {snap : Snapshot} {out input : V} {m k : String} {P : String → Prop}

open Rule.Source Rule.Progress Rule.Space

variable {φ : V → Prop} {expr : E} {rs : List Recipe} {f : Formula}

open Delta.KeyImpact

variable {p : Actor} {part : V}

variable {gate : E} {dest : Exit} {j : Nat} {a seat : String} {result meta x : V}
  {board : Panel} {vs : List V} {tpe : Ty}

open Delta
variable {v : Joint.View} {readout : Read} {msg : Message} {after : State}

def excludes : V → Bool
  | .pair (.key "模组" m) (.pair (.key "规则" k) _) =>
    !(m == "LL" || m == "MZ") || !["BTX.R8","BTX+.R8","AHR.R10","HSA.R1"].contains k
  | _ => true

theorem no_overrides (native : r.m = "MZ" ∨ r.m = "LL") (sides : Sides r.m g.p) :
    "BTX.R8" ∉ g.p.x ∧ "BTX+.R8" ∉ g.p.x ∧ "AHR.R10" ∉ g.p.x ∧ g.p.y ≠ "HSA.R1" := by
  have table : (Rule.Progress.items Constants.rules).all excludes = true := by decide +kernel
  have no (k : String) (b : Bool) (row : RuleSide r.m k b) :
      k ∉ ["BTX.R8","BTX+.R8","AHR.R10","HSA.R1"] := by
    obtain ⟨witness,inside⟩ := row
    have ok := List.all_eq_true.mp table (.pair (.key "模组" r.m) (.pair (.key "规则" k) (.pair (.b b) witness))) inside
    clear inside
    change ((!(r.m == "LL" || r.m == "MZ")) || !["BTX.R8","BTX+.R8","AHR.R10","HSA.R1"].contains k) = true at ok
    rcases native with h|h <;> simpa [h] using ok
  exact ⟨fun h => no _ _ (sides.other _ h) (by decide),fun h => no _ _ (sides.other _ h) (by decide),
    fun h => no _ _ (sides.other _ h) (by decide),fun h => no _ _ sides.main (by rw [h];decide)⟩

theorem Basis.reveals_at (basis : Basis s t)
    (init : Start q (d.json r g) root) (dec : Decoded r g cap i d)
    (native : r.m = "MZ" ∨ r.m = "LL") (prev : Reach Round.program root s)
    (seen : Reach Round.program root t) (auth : seat ∈ who)
    (live : (Received s seat).live a = true → (Received t seat).live a = true)
    (ok : reveals (exactScope r g d) (Received s seat) a k
      ((exactScope r g d).current (Received s seat) a (Real.slot g d a)) = true) :
    reveals (exactScope r g d) (Received t seat) a k
      ((exactScope r g d).current (Received t seat) a (Real.slot g d a)) = true := by
  have safe := intact_origin dec init
  obtain ⟨meter,rack⟩ := basis.present (a := a) (Supplies.reachable init.1 prev auth safe)
    (Supplies.reachable init.1 seen auth safe)
  obtain ⟨btx,plus,ahr,hsa⟩ := no_overrides (g:=g) native (sides_actual dec init)
  have same : (exactScope r g d).current (Received t seat) a (Real.slot g d a) =
      (exactScope r g d).current (Received s seat) a (Real.slot g d a) := by
    simp [Scope.current,Scope.dealt,show (exactScope r g d).plan = g.p from rfl,
      btx,plus,ahr,hsa,meter]
    rw [rack]
  rw [same]
  simp only [reveals,Bool.or_eq_true,Bool.and_eq_true] at ok ⊢
  exact ok.imp_right (fun h => ⟨⟨⟨h.1.1.1,live h.1.1.2⟩,h.1.2⟩,h.2⟩)

def PreserveLiving (root : State) (seat : String) :=
  ∀ ⦃s t u sel lbl en gate dest n l ms⦄,
    Before root s t sel lbl en gate dest → ActualStep t u n l ms → n.node.point = 311 →
    t.now.lookup "moves" = some (.many .seq locT []) →
    t.now.lookup "deathRequests" = some (.many .bag Death.requestTy []) →
    ∀ k, (Received s seat).live k = true →
      (Received t seat).live k = true ∧ (Received u seat).live k = true

theorem via_living (dec : Decoded r g cap i d) (init : Start q (d.json r g) root)
    (auth : v.seat ∈ who)
    (read : Notice.ReadAt root t v.seat readout s after n l ms env mid raw old post wire msg)
    (kind : readout.kind = "揭示") (point : n.node.point = 311)
    (keep : PreserveLiving root v.seat) :
    Notice.Use.PairOK (observed t q v) r g d readout := by
  have pc := pc_key init.1 read.prev read.norm
  have label := read.name.trans kind
  obtain ⟨p,start,sel,lbl,en,gate,dest,eq,before,native,j,_,_,_,hi,ran,used,visible⟩ :=
    source311 dec init read.prev pc read.origin point read.inside label
  obtain ⟨x,stored,same⟩ := frozen_notice init.1 read.prev read.origin
    (Invariant.reachable_layout init.1 read.prev).1 point read.inside label
  obtain ⟨actor,player⟩ := before.player dec init stored hi
  obtain ⟨name,title⟩ := current_or_fake dec init before.prev (before.board dec init auth)
    player ran used visible
  have event : readout.msg = ("揭示",[actor,p.2]) := by
    rw [←read.args,eq,←name];rfl
  refine Notice.Use.true_pair dec init event ⟨player.1,?_⟩
  have notAHR : r.m ≠ "AHR" := by rcases native with e|e <;> rw [e] <;> decide
  rw [Notice.Use.screen,Disclosure.elsewhere (.inl notAHR)]
  have act : ActualStep s after n l ms := ⟨read.norm,read.lab,read.execute,read.sent⟩
  obtain ⟨moves,deaths⟩ := before.requests dec init stored
  have lives := keep before act point moves deaths actor
  rcases Notice.Use.prior_side dec init auth read with left|right
  · rw [left]
    exact before.basis.reveals_at init dec native before.prev read.prev auth (fun h => (lives h).1) title
  rw [right]
  obtain ⟨_,_,proof⟩ := before.steady dec init stored
  have last := previous_basis init.1 read.prev read.origin read.execute point proof.2.2.1 proof.2.2.2
  exact (before.basis.trans last).reveals_at init dec native before.prev (.extend read.prev act.edge)
    auth (fun h => (lives h).2) title

end Joint.ModuleSupport.Origin.Track
