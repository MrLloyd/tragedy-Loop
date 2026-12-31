import Protagonist.ModuleEndMzResult

/-! 按同一正式主线的目录项分合 G9。疑似旧失败、尚无出口、初区未知，
    各自仅按程序的原守卫放行。增槽日志由独立跨步定理提供。 -/
namespace Joint.ModuleSupport.Delta
open Rule Rule.Machine Rule.Space.Cost Rule.Space.Safety Rule.Progress Rule.Deal.Evidence
  Rule.Deal Rule.Casting SlotRelation CastStage Real Origin Origins
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

variable {a : String} {root u : State} {e : Section}
  {q : Query} {r : Seed} {g : Input} {d : Digits} {cap i : Nat}
  {env : Row} {raw : V} {old : List Message}


open StartRound
variable {s t x y : State} {k : String} {vis : Joint.View} {b : Read}
    {pre tail xs : List Read} {n : Normal} {l : Label} {ms : List Message}


namespace Verdict
open Rule.Agree Rule.Source Rule.Event.Evidence
open Rule.Space
variable {mid post : Snapshot} {wire : V} {j : Lean.Json}
  {num cycle : Nat} {title : String} {rs : List Read}
  {lib : Library} {snap : Snapshot} {v1 v2 : V} {expr : E} {val : V}


def scopeOk : V → Bool
  | .pair (.key _ m) (.pair (.key _ k) _) =>
    (!["FS.R1","FS.R2"].contains k || m == "FS") &&
    (k != "WM.R5" || m == "WM") && (k != "MC.R12" || m == "MC")
  | _ => false

theorem correct : (Rule.Progress.items Constants.rules).all scopeOk := by decide +kernel

theorem check {m k b} (mem : RuleSide m k b) :
    (k ∈ ["FS.R1","FS.R2"] → m = "FS") ∧ (k = "WM.R5" → m = "WM") ∧
      (k = "MC.R12" → m = "MC") := by
  obtain ⟨_,inside⟩ := mem
  have c := List.all_eq_true.mp correct _ inside
  simp only [scopeOk,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,bne_iff_ne,
    Bool.not_eq_true',Bool.eq_false_iff,List.contains_iff_mem] at c
  exact ⟨fun f => c.1.1.resolve_left (fun h => h (List.contains_iff_mem.mpr f)),
    fun f => c.1.2.resolve_left (fun h => h f),fun f => c.2.resolve_left (fun h => h f)⟩

theorem other_cases (h : AtEnd root vis.seat e u env raw old)
    (dec : Decoded r g cap i d) (init : Start q (d.json r g) root)
    (loaded : ∃ p, Make.loadSlots r.m p = .ok g.p)
    (arr : Arrived root t vis.seat e u) (other : q.header.m ≠ "FS") (nonFS : r.m ≠ "FS")
    (side : RuleSide r.m k true) (clear : k ∉ InitialZone.witchKeys)
    (wm : r.m = "WM" → Matches u (observed t q vis) r g d e "WM.R5") :
    Matches u (observed t q vis) r g d e k := by
  by_cases prev : k ∈ priorRules
  · have all : priorRules.all (fun k =>
        (InitialZone.witchKeys ++ HistoryAt.historical ++ ["MZ.R3","AHR.R3","WM.R5"]).contains k) :=
      by decide +kernel
    have which := List.contains_iff_mem.mp (List.all_eq_true.mp all k prev)
    rcases List.mem_append.mp which with yes|options
    · exact HistoryAt.history_match h dec init arr.1 other side ((List.mem_append.mp yes).resolve_left clear)
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at options
      rcases options with rfl|rfl|rfl
      · exact MzReport.complete h dec init arr other
      · exact ConditionCard.complete h dec init loaded
      · exact wm ((check side).2.1 rfl)
  · exact h.current_cases dec init side.listed (fun p => nonFS ((check side).1 p)) prev

theorem verdict (h : AtEnd root vis.seat e u env raw old)
    (dec : Decoded r g cap i d) (init : Start q (d.json r g) root)
    (loaded : ∃ p, Make.loadSlots r.m p = .ok g.p)
    (arr : Arrived root t vis.seat e u) (other : q.header.m ≠ "FS") (nonFS : r.m ≠ "FS")
    (wm : r.m = "WM" → Matches u (observed t q vis) r g d e "WM.R5") :
    EndOK (observed t q vis) (exactScope r g d) e := by
  obtain ⟨k,active,base⟩ := h.at_main dec init
  obtain ⟨used,side⟩ := h.selected_y dec init arr.1 other active
  rw [EndOK]
  refine ⟨h.friends dec init,?_⟩
  split
  · trivial
  next guard =>
    have ok : Prior.previous (observed t q vis) e ≠ true :=
      fun yes => guard (Bool.or_eq_true_iff.mpr (.inl yes))
    have seen := h.failed dec init
    rw [and_iff_left (Prior.known_before h dec init arr other ok),base] at seen
    rw [used]
    dsimp only
    split
    · trivial
    next valid =>
      by_cases initial : k ∈ InitialZone.witchKeys
      · exact InitialZone.witch_check h dec init arr.1 other initial used valid seen
      · exact seen.trans (other_cases h dec init loaded arr other nonFS side initial wm)

theorem before_end (incomplete : e.exit = none ∧ e.has "失败" = false) (c : Context) (p : Scope) :
    EndOK c p e := by simp [EndOK,FriendsOK,incomplete.1,incomplete.2]

end Verdict

end Joint.ModuleSupport.Delta
