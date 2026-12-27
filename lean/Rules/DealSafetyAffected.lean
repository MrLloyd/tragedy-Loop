import Rules.DealSafetyReserve
namespace Rule.Deal.Evidence
open Casting Rule.Space Rule.Space.Safety Rule.Space.Cost Machine

theorem writer_grant {k} (h : writer k = .grant) : k = "友好提交" := by
  unfold writer at h
  repeat' first | split at h | contradiction | exact beq_iff_eq.mp (by assumption)

theorem writer_reveal {k} (h : writer k = .reveal) : k = "翻开" := by
  unfold writer at h
  repeat' first | split at h | contradiction | exact beq_iff_eq.mp (by assumption)

theorem writer_clear {k} (h : writer k = .clear) : k = "回收" := by
  unfold writer at h
  repeat' first | split at h | contradiction | exact beq_iff_eq.mp (by assumption)

theorem zone_eval {p n s l u xs pt name body} (run : execute p s n l = .ok u)
    (write : callsZone n.node pt name = true)
    (linked : Linked p.library name "_单位" body) (held : Holds (snapshot u) xs) :
    ∃ mid lib, (n.node.effect.pre = [] → mid = snapshot s) ∧
      eval lib (restrict p.schema pt mid) [("_单位",.b true)] body =
        .ok (.many .seq entryT (xs.map Token.value)) := by
  obtain ⟨env,_,bound,_⟩ := executed_event run
  obtain ⟨point,patch⟩ := calls_zone write
  obtain ⟨before,mid,value,pre,put,e,now⟩ := commit_lookup run bound patch
  have arg : eval p.library (restrict p.schema n.node.point mid) (env ++ n.env) (.b true) =
      .ok (.b true) := by rw [E.b,eval.eq_1]; rfl
  obtain ⟨lib,call⟩ := applied linked arg
  rw [←point]
  refine ⟨mid,lib,?_,call.symm.trans (e.trans (congrArg Except.ok
    (Option.some.inj (now.symm.trans held))))⟩
  intro empty
  rw [empty] at pre
  cases pre
  cases put
  rfl

theorem zone_simple {p n s l u xs pt name body} (run : execute p s n l = .ok u)
    (write : (n.node.effect.pre.isEmpty && callsZone n.node pt name) = true)
    (linked : Linked p.library name "_单位" body) (held : Holds (snapshot u) xs) :
    ∃ lib, eval lib (restrict p.schema pt (snapshot s)) [("_单位",.b true)] body =
      .ok (.many .seq entryT (xs.map Token.value)) := by
  obtain ⟨pre,patch⟩ := Bool.and_eq_true_iff.mp write
  obtain ⟨mid,lib,eq,eval⟩ := zone_eval run patch linked held
  rw [eq (by simpa using pre)] at eval
  exact ⟨lib,eval⟩

theorem changed {n s l u xs ys next} (verified : verify Round.program = .ok ())
    (run : execute Round.program s n l = .ok u) (shape : patchShape n.node = true)
    (old : Holds (snapshot s) xs) (new : Holds (snapshot u) ys)
    (prior : At s xs (stage n.node.key)) (arc : allowed n.node.key (.jump next) = true)
    (kind : writer n.node.key = .deal ∨ writer n.node.key = .grant ∨
      writer n.node.key = .reveal ∨ writer n.node.key = .clear) :
    At u ys (stage next) := by
  obtain ⟨dealLink,openLink,recoverLink,grantLink⟩ := wired_calls verified
  rcases kind with h|h|h|h <;> simp only [allowed,patchShape,h,beq_iff_eq] at arc shape <;> rw [arc]
  · obtain ⟨_,_,_,run⟩ := zone_eval run shape dealLink new
    exact reserve_new run
  · rw [writer_grant h] at prior
    obtain ⟨lib,returned⟩ := zone_simple run shape grantLink new
    have see : grant Round.program.schema 203 .now "zones" = some (.many .seq entryT) := by decide +kernel
    exact reserve_granted (visible_zones old see) prior returned
  · rw [writer_reveal h] at prior
    change Daily xs [] 3 at prior
    obtain ⟨lib,revealed⟩ := zone_simple run shape openLink new
    have see : grant Round.program.schema 21 .now "zones" = some (.many .seq entryT) := by decide +kernel
    have rel := reveal_rows (visible_zones old see) revealed
    exact ⟨fun p hp => ready_after_reveal rel (prior.kept p hp),revealed_clean rel⟩
  · rw [writer_clear h] at prior
    change At s xs .revealed at prior
    rw [At] at prior
    obtain ⟨lib,recovered⟩ := zone_simple run shape recoverLink new
    have see : grant Round.program.schema 32 .now "zones" = some (.many .seq entryT) := by decide +kernel
    exact reserve_recovered (visible_zones old see) prior.2 prior.1 recovered

theorem unchanged {n s l u xs next}
    (run : execute Round.program s n l = .ok u) (shape : patchShape n.node = true)
    (old : Holds (snapshot s) xs) (prior : At s xs (stage n.node.key))
    (arc : allowed n.node.key (.jump next) = true) (kind : writer n.node.key = .unchanged) :
    ReadyAt u next := by
  simp only [allowed,patchShape,kind,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at arc shape
  have keep := untouched (k := "zones") run (by simpa using shape)
  refine ⟨xs,keep.trans old,?_⟩
  rcases arc with (off|⟨a,b⟩)|⟨a,b⟩
  · rw [off]; trivial
  · rw [a] at prior; rw [b]; exact prior
  · rw [a] at prior; rw [b]; exact prior

end Rule.Deal.Evidence
