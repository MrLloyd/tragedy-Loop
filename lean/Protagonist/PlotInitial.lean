import Protagonist.PlotPublic
import Protagonist.PlotUnique
import Protagonist.ModuleClockFlow

/-! 起盘将隐藏的未变化领地留给同一制作。第五阶段任意提交前已清除跟随位置快照。 -/
namespace Joint.Plot
open Rule Rule.Machine Rule.Deal Rule.Ledger Rule.Event.Evidence Rule.Space.Cost
  Rule.Space.Safety Rule.Progress Joint.ModuleSupport.Delta
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000

def FirstLand (p : Choice) (first : State) :=
  ∀ z ∈ boardNames, first.now.lookup "territory" = some (.just (.key "区域" z)) →
    p.territory = some z

theorem Aligned.initial {p j first}
    (init : Flow.beginGame Round.program Round.extra j = .ok first)
    (land : FirstLand p first) : Aligned p first.now {} := by
  refine ⟨initial_time init,?_,?_,?_,land⟩
  · intro z _ vals actual
    have nil : first.now.lookup "tokens" = some (cells []) :=
      initial_field init (by decide) (by decide +kernel) rfl
    rw [nil] at actual
    cases injective.mp (Option.some.inj actual)
    rfl
  · intro a z appeared
    have current : first.now.lookup "loc" = some (.many .seq locT []) :=
      initial_field init (by decide) (by decide +kernel) rfl
    have settled : first.now.lookup "settledLoc" = some (.many .seq locT []) :=
      initial_field init (by decide) (by decide +kernel) rfl
    simp [ShownAt,shown,Invariant.items,settled,current] at appeared
  · intro a _ attached
    have nil : first.now.lookup "attached" = some (.many .seq placeT []) :=
      initial_field init (by decide) (by decide +kernel) rfl
    simp [Invariant.items,nil] at attached

theorem Aligned.sites {p j first s old}
    (h : Aligned p s.now old)
    (verified : verify Round.program = .ok ())
    (init : Flow.beginGame Round.program Round.extra j = .ok first)
    (reach : Reach Round.program first s) (pc : s.pc = pcAt "任意提交") :
    VisibleSites p old s.now := by
  refine ⟨fun a z pos => h.person a z ?_,h.extra,h.land⟩
  have blank : Invariant.items s.now "settledLoc" = [] := by
    rw [Invariant.items,loc_at_commit verified init reach pc]
  simpa only [ShownAt,shown,blank,List.isEmpty_nil,if_true] using pos


open Rule.Casting Rule.Space Rule.Deal.Evidence

def landWrite := pureDef "G5.领地" (.opt areaT) (ex "territory")

theorem landLink : locate landWrite.key Round.program.library =
    some (landWrite,suffix Round.program.library landWrite.key) := by rfl

theorem landCopied {j first} (init : Flow.beginGame Round.program Round.extra j = .ok first) :
    first.now.lookup "territory" = first.now.lookup "extra.territory" := by
  unfold Flow.beginGame at init
  obtain ⟨r,_,init⟩ := ok_bind init
  obtain ⟨vals,writes,init⟩ := ok_bind init
  obtain ⟨out,put,init⟩ := ok_bind init
  cases init
  rw [initialWrites,List.mapM_cons,List.mapM_cons] at writes
  obtain ⟨_,_,rest⟩ := ok_bind writes
  obtain ⟨_,second,done1⟩ := ok_bind rest
  cases done1
  obtain ⟨_,ready,next⟩ := ok_bind second
  obtain ⟨_,_,done2⟩ := ok_bind next
  cases done2
  obtain ⟨_,_,ready⟩ := ok_bind ready
  obtain ⟨v,e,d⟩ := ok_bind ready
  cases d
  obtain ⟨_,_,formed⟩ := Event.Bound.call_result landLink e
  have keep : allow Round.program.schema 0 "extra.territory" = none := by decide +kernel
  have see : grant Round.program.schema 0 .now "extra.territory" = some (.opt areaT) :=
    by decide +kernel
  have value : out.now.lookup "territory" = some v :=
    install_present put (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  change eval _ _ _ (.field .now "extra.territory") = .ok v at formed
  rw [eval.eq_3,readAt,restrict,visible_lookup see] at formed
  exact value.trans ((need_hit formed).symm.trans ((install_frame put).2.2 _ (.inr keep)).symm)

end Joint.Plot
