import Protagonist.ModuleEndDemandMove

/-! 授权实收的主死一定带有同一正式中盘的主死位。
    311 的额外公告按前驱 310 的冻结表实际求值排除。 -/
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


namespace Prior
open Rule.Agree Rule.Source Rule.Event.Evidence
open Rule.Space
variable {mid post : Snapshot} {wire : V} {j : Lean.Json}
  {num cycle : Nat} {title : String} {rs : List Read}
  {lib : Library} {snap : Snapshot} {v1 v2 : V} {expr : E} {val : V}


theorem hero_record (dec : Decoded r g cap i d) (init : Start q (d.json r g) root)
    (prev : Reach Round.program root s) (act : ActualStep s t n l ms)
    (h : FromStep s n l ms env mid raw old post wire)
    (mem : b ∈ slice s a ms) (kind : b.kind = "主人公死亡") :
    danger (Rule.Source.view mid) := by
  obtain ⟨_,_,_,tr⟩ := act.transit init.1 prev
  have keep : Action.relevant b.msg = true := by
    unfold Read.kind at kind
    rw [Action.relevant,kind]; rfl
  obtain ⟨ok,m,inside,_,tag,_⟩ := Tagged.receipt init.1 prev h mem keep
  rw [kind] at ok tag
  obtain ⟨x,y,msg,_⟩ := Tagged.message h.decoded inside
  rw [tag] at msg
  have checked := List.all_eq_true.mp reviewed _ h.node
  rw [ok,Bool.not_true,Bool.false_or] at checked
  have read := h.read
  rw [Rule.Source.actual_view h.node] at read
  refine from_hero ?_ checked read msg
  intro batch
  obtain ⟨pt,prior⟩ := Bool.and_eq_true_iff.mp batch
  obtain ⟨v,look,all⟩ := at_311 dec init prev tr.pc h.node (beq_iff_eq.mp pt)
  exact ⟨v,(visible_lookup (t := seqT Event.impactT) (by rfl) _).trans
    ((h.frame prior).trans look),all⟩

end Prior

end Joint.ModuleSupport.Delta
