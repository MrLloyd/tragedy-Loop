import Protagonist.EntrySources
import Protagonist.PlotActual
import Rules.Certified

/-! 第四层覆盖义务在 H/F 原地址上的实例。由当前授权取完整公开历史。
    旧页保留其原始计划和上限，不能借助 U 的公平性替它证明未误删。 -/
namespace Joint.CastStage
open Lean Rule Machine EntrySources ModuleSupport.Delta SlotRelation
set_option maxRecDepth 22000
set_option maxHeartbeats 2000000

variable {q : Query} {s : Session} {o : Origin} {j : Json}
    {root t : State} {ls : List Label} {cap i : Nat}

theorem fs_given
    (source : Built o.plan) {v : Joint.View} {vs : Target} (cols : q.target = v :: vs)
    (seat : v.seat ∈ who) (fs : q.header.m = "FS")
    (init : Start q j root) (ok : Intact root)
    (run : replay Round.program root ls = .ok t) (hit : exactView q.target t = true) :
    Reads o q cap i j := by
  intro page k pos d dec json
  subst j
  have mode := (ModuleSupport.Calendar.agreement cols init dec).1.trans fs
  have data : fsStructure page.input.p = true ∧ fsFronts page.input.p = true := by
    rcases source with ⟨_,made⟩|blank
    · exact FSTable.generated made mode pos
    · have m := panel_plan (located pos)
      rw [blank] at m
      cases m
  obtain ⟨owner,roles,choice⟩ := choose dec data.1 init
  have owned : OwnerAt _ _ _ _ _ owner :=
    ⟨dec,ModuleSupport.parsed_ok dec init,data.2,roles⟩
  have sel := checked_selection data.1
  apply (full_choice_iff cols fs hit dec).mpr
  right
  refine ⟨_,choice,Plot.path_of_actual Invariant.installed_verify init.1 ok seat ?_
    (fun _ reach => (fs_config dec init reach mode sel).1)
    (fun _ reach pc => owned.in_game init Invariant.installed_verify mode sel reach pc) run⟩
  intro z _ land
  rw [configured dec init .initial (k := "extra.territory") (by decide)] at land
  change some (CastWire.keyField d.ex "territory" "区域") = _ at land
  change parameter d.ex "territory" = some z
  cases e : parameter d.ex "territory" <;>
    simp [CastWire.keyField,CastWire.vKey,e] at land
  exact congrArg some land

def Revisit (s : Session) (o : Origin) :=
  o = s.origin ∨ (∃ p ∈ s.recovery, p.origin = o) ∨
    ∃ d ∈ s.table.deferred, d.page.origin = o

theorem Revisit.built (whereAt : Revisit s o) (h : Issued s) : Built o.plan := by
  rcases whereAt with rfl|⟨p,hp,rfl⟩|⟨d,hd,rfl⟩
  · exact h.made
  · exact (h.held p hp).1
  · exact (h.pending d hd).1

theorem Revisit.prefix_of (whereAt : Revisit s o) (h : Issued s) :
    s.plan.q.extendsOld o.plan.q = true := by
  rcases whereAt with rfl|⟨p,hp,rfl⟩|⟨d,hd,rfl⟩
  · exact Fourth.extends_self _
  · exact (h.held p hp).2
  · exact (h.pending d hd).2

theorem fs_select {lines} (session : EntryCoverage.feed none lines = some s)
    (origin : Revisit s o) (fs : s.plan.q.header.m = "FS")
    (init : Start s.plan.q j root) (ok : Intact root)
    (run : replay Round.program root ls = .ok t) (hit : exactView s.plan.q.target t = true) :
    Session.selectCandidate s.plan.q o cap i = some (some j) ↔
      (o.plan.family (atCap o cap)).get i = some j := by
  have auth := EntrySources.actual session
  obtain ⟨v,vs,cols,seat⟩ := auth.first
  exact ⟨select_sound,fun got =>
    selection init (Receipt.necessary init run hit) ⟨got,fs_given (origin.built auth) cols seat fs init ok run hit⟩⟩

end Joint.CastStage
