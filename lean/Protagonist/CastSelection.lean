import Protagonist.CastWireSupport
import Protagonist.ModuleGrant
import Protagonist.PlotProof
import Protagonist.ReceiptProof

/-! H/F 保留结论逐原地址陈述，不经全域铺排。 -/
namespace Joint.CastStage
open Lean Rule Machine SlotRelation
variable {o : Origin} {q : Query} {v : Joint.View} {vs : Target}
  {cap i : Nat} {j : Json} {root t : State} {ls : List Label}

def atCap (o : Origin) (cap : Nat) := if o.shared.isSome then 0 else cap

def Reads (o : Origin) (q : Query) (cap i : Nat) (j : Json) : Prop :=
  let c := atCap o cap
  ∀ t k, atPage (o.plan.panels c) i = some (t,k) →
    ∀ d, Decoded o.plan.seed t.input c k d → d.json o.plan.seed t.input = j →
      ObservationSupport t.input d (Session.observations q)

theorem selection (init : Start q j root) (order : Receipt.keep q.target = true) :
    (o.plan.family (atCap o cap)).get i = some j ∧ Reads o q cap i j →
      Session.selectCandidate q o cap i = some (some j) := by
  rintro ⟨got,read⟩
  apply select_kept got init order
  dsimp only
  intro p k pos d dec eq
  have begin := init.1
  unfold Flow.beginGame at begin
  obtain ⟨r,legal,_⟩ := SlotBridge.bindOK.mp begin
  exact ⟨read p k pos d dec eq,r,legal,CastWire.support dec (eq.symm ▸ legal)⟩

theorem quiet_fs (cols : q.target = v :: vs) (m : q.header.m = "FS")
    (hit : exactView q.target t = true) (quiet : Plot.extract (visible t v.seat) = [])
    (g : Input) (d : Digits) : ObservationSupport g d (Session.observations q) := by
  have blank := (Plot.prepare_of_exact cols m hit).trans quiet
  have hdr : (ModuleSupport.prepare q).header.m = "FS" := by
    unfold ModuleSupport.prepare
    rw [cols]
    exact m
  have pass (u : Given) ds ex : Session.observations q g.p g.names u ds ex = true := by
    simp [Session.observations,ModuleSupport.Context.keep,hdr,Plot.Context.keep,blank]
  exact ⟨pass ..,pass ..,pass ..,fun u _ => pass ..⟩

theorem initial_iff (cols : q.target = v :: vs)
    (init : Start q j root) (hit : exactView q.target root = true) :
    Session.selectCandidate q o cap i = some (some j) ↔
      (o.plan.family (atCap o cap)).get i = some j := by
  have run : replay Round.program root [] = .ok root := rfl
  refine ⟨select_sound,fun got => selection init (Receipt.necessary init run hit) ⟨got,?_⟩⟩
  intro p k pos d dec eq
  by_cases fs : q.header.m = "FS"
  · apply quiet_fs cols fs hit _ p.input d
    simp [visible,ModuleSupport.start_log init,Plot.extract]
  · exact ModuleSupport.start_kept cols init hit fs _ _

theorem before_trigger (cols : q.target = v :: vs)
    (init : Start q j root) (run : replay Round.program root ls = .ok t)
    (hit : exactView q.target t = true)
    (fs : q.header.m = "FS" → Plot.extract (visible t v.seat) = [])
    (others : q.header.m ≠ "FS" → ∀ a, ModuleSupport.ActualRead root t v.seat a →
      ¬ ModuleSupport.Trigger a) :
    Session.selectCandidate q o cap i = some (some j) ↔
      (o.plan.family (atCap o cap)).get i = some j := by
  refine ⟨select_sound,fun got => selection init (Receipt.necessary init run hit) ⟨got,?_⟩⟩
  intro p k pos d dec eq
  by_cases m : q.header.m = "FS"
  · exact quiet_fs cols m hit (fs m) _ _
  · exact ModuleSupport.before_read_kept cols init run hit m (others m) _ _

end Joint.CastStage
