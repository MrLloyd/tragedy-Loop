import Protagonist.ModuleCleanCast
import Protagonist.PlotPanelClean
import Protagonist.ModuleDate

/-! 原地址真实行从初始化到每个交付时点的分隔符证明。验算所需
    的正规化与输入域在证明内部从同一历史取得。 -/
namespace Joint.ModuleSupport.Delta
open Rule Rule.Machine CastStage SlotRelation Origin
set_option maxRecDepth 22000
set_option maxHeartbeats 1400000

variable {s : Seed} {g : Input} {d : Digits} {cap i : Nat}
    {q : Query} {root t : State}

theorem intact_origin (dec : Decoded s g cap i d) (init : Start q (d.json s g) root) : Intact root := by
  have start : Stable (snapshot root) := by
    refine safe_start init.1 ?_
    intro r parsed
    rw [CastWire.decoded_row dec ((Casting.legal_iff _ _).mp parsed).1]
    exact listed_actual dec init
  intro src n l ms env mid raw old post wire path norm lab h w xs avail display
  obtain ⟨u,ran,reached⟩ := actual_run init.1 path norm lab
  refine display_clean avail display ?_ ?_
  · have eq : u.now = post.now := congrArg State.now (h.recorded ran)
    rw [← eq]
    exact protected_path init.1 start reached
  · rw [h.frozen.2.2.1]
    exact protected_path init.1 start path

theorem observed_dates {v : Joint.View} {vs : Target} {ls : List Label}
    (cols : q.target = v :: vs) (init : Start q (d.json s g) root)
    (run : replay Round.program root ls = .ok t) (hit : exactView q.target t = true)
    (dec : Decoded s g cap i d) :
    ∀ e ∈ (observed t q v).events, Scheduled d e.date e.code :=
  observed_events cols init run hit dec (date_synced init (intact_origin dec init) _)

end Joint.ModuleSupport.Delta
