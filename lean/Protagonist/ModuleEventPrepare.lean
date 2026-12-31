import Protagonist.ModuleEventSection
import Protagonist.ModuleEndKeys
import Protagonist.ModuleBoardPayload

/-! 公告发生判据取实际 301 预写的当事者清单与群体版图。保留侦探
    选区和无选择两个节点及各自绑定，不用公告标题复算候选域。 -/
namespace Joint.ModuleSupport.Origin
open Rule Rule.Agree Rule.Space.Cost Rule.Space.Safety Rule.Machine
  Rule.Deal Rule.Deal.Evidence Rule.Event.Evidence SlotRelation CastStage Real Delta
open Rule.Casting hiding card
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {q : Query} {r : Seed} {g : Input} {d : Digits} {cap i : Nat}
    {root s u t : State} {n : Normal} {l : Label} {ms : List Message}
    {env : Row} {mid post : Snapshot} {raw wire : V} {old : List Message}
    {a : String} {e : Section} {note key actor : String}

def actualInputs (n : Node) :=
  n.point != 301 ||
  (n.key == "七事件" &&
    (containsWrite n.effect.pre "eventActors" (.call Rule.Event.getActors.key Rule.Event.detectiveOrigin) ||
     containsWrite n.effect.pre "eventActors" (.call Rule.Event.getActors.key Flow.x)) &&
    containsWrite n.effect.pre "actorZone" (.cond Rule.Event.meeting Rule.Event.byZone Rule.Event.nowhere))

theorem real_inputs : Round.program.nodes.all actualInputs = true := by decide +kernel

theorem FromStep.pre_read (h : FromStep s n l ms env mid raw old post wire)
    {k : String} {x : E} (written : containsWrite n.node.effect.pre k x = true) :
    ∃ y, eval Round.program.library (Source.view (snapshot s)) env x = .ok y ∧
      mid.now.lookup k = some y := by
  obtain ⟨_,pre,before⟩ := h.before
  obtain ⟨y,read,put⟩ := written_eval pre (containsWrite_mem written)
  rw [Source.actual_view h.node] at read
  exact ⟨y,read,install_present before put⟩

theorem Announcement.inputs (h : Announcement d root t a e s u n l ms env mid raw old post wire) :
    n.node.key = "七事件" ∧
    (∃ choice vals, (choice = Rule.Event.detectiveOrigin ∨ choice = Flow.x) ∧
      eval Round.program.library (Source.view (snapshot s)) env
        (.call Rule.Event.getActors.key choice) = .ok vals ∧
      (Source.view mid).now.lookup "eventActors" = some vals) ∧
    ∃ z, eval Round.program.library (Source.view (snapshot s)) env
      (.cond Rule.Event.meeting Rule.Event.byZone Rule.Event.nowhere) = .ok z ∧
      (Source.view mid).now.lookup "actorZone" = some z := by
  have info := List.all_eq_true.mp real_inputs _ h.step.node
  simp only [actualInputs,h.point,bne_self_eq_false,Bool.false_or,Bool.and_eq_true,
    Bool.or_eq_true,beq_iff_eq] at info
  have actors := show (Source.view mid).now.lookup "eventActors" = mid.now.lookup "eventActors" from
    visible_lookup (by rfl) _
  have area := show (Source.view mid).now.lookup "actorZone" = mid.now.lookup "actorZone" from
    visible_lookup (by rfl) _
  rw [actors,area]
  refine ⟨info.1.1,?_,h.step.pre_read info.2⟩
  rcases info.1.2 with x|x
  · obtain ⟨_,read,put⟩ := h.step.pre_read x
    exact ⟨_,_,.inl rfl,read,put⟩
  · obtain ⟨_,read,put⟩ := h.step.pre_read x
    exact ⟨_,_,.inr rfl,read,put⟩

theorem Announcement.at_board (h : Announcement d root t a e s u n l ms env mid raw old post wire)
    (dec : Decoded r g cap i d) (init : Start q (d.json r g) root) :
    Board r g d s.now e.start.prior (Source.view (snapshot s)) := by
  have hop : Hop a s u (slice s a ms) := ⟨n,l,ms,h.norm,h.legal,h.edge,h.sent,rfl⟩
  obtain ⟨_,_,_,_,_,_,tr,norm,_⟩ := hop.used init.1 h.pre
  cases Except.ok.inj (norm.symm.trans h.norm)
  have pc := tr.pc
  rw [h.inputs.1] at pc
  rw [h.prior]
  refine board_at dec init h.pre pc (by decide) (by decide) h.seat ?_
  have available : boardKeys.all (fun k => (grant Round.program.schema 310 .now k).isSome) = true :=
    by decide +kernel
  intro k mem
  obtain ⟨ty,read⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp available k mem)
  exact visible_lookup read _

end Joint.ModuleSupport.Origin
