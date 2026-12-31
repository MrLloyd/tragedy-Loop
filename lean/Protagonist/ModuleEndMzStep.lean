import Protagonist.ModuleEndMzFrozen

/-! 在复原与轮末之间穷尽“揭示”的写入点和消息点。 -/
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


namespace MzReport
open Rule.Agree Rule.Source Rule.Event.Evidence
open Rule.Space
variable {mid post : Snapshot} {wire : V} {j : Lean.Json}
  {num cycle : Nat} {title : String} {rs : List Read}
  {lib : Library} {snap : Snapshot} {v1 v2 : V} {expr : E} {val : V}

open Rule.Friendly Rule.Round Notice

open Rule.Dusk

def cleanStep (n : Node) :=
  (n.key == "复原" && preReset n "revealed" (.many .seq (.pair cardT roleT) [])) ||
  n.key == "轮末" || [203,207,218,311].contains n.point ||
  (stableField n "revealed" && (!Tagged.allowed n.point "揭示" ||
    Tagged.clean 0 (fun _ => false) false none n.effect.messages)) ||
  (sameE n.effect.messages (Casting.expr "G4.死时全消息") &&
    containsWrite n.effect.patch "revealed" (Casting.expr "G4.死时揭示表") &&
    Rule.Source.prior n "revealed")


theorem all_nodes : program.nodes.all cleanStep = true := by decide +kernel

theorem actual (init : Flow.beginGame program extra j = .ok root)
    (prev : Reach program root s)
    (h : FromStep s n l ms env mid raw old post wire)
    (ran : execute program s n l = .ok t) (auth : a ∈ who) (mem : k ∈ permitted)
    (reset : n.node.key ≠ "复原") (stop : n.node.key ≠ "轮末") :
    changedAt s t a old k := by
  have full := (Invariant.reachable_layout init prev).1
  have shape := List.all_eq_true.mp all_nodes _ h.node
  simp only [cleanStep,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,reset,stop,false_and,
    false_or,List.contains_iff_mem] at shape
  rcases shape with (special|⟨stable,quiet⟩)|⟨⟨source,update⟩,before⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at special
    rcases special with p|p|p|p
    · exact access203 h full p ran auth mem
    · exact access207 h full p ran auth
    · exact access218 h full p ran auth
    · exact access311 init prev h full p ran auth
  · have off : ¬issued a old k := by
      rintro ⟨m,member,_,kind,_⟩
      rcases quiet with no|ok
      · have allowed := Tagged.point init prev h member
        rw [kind] at allowed
        simp [allowed] at no
      · have clean := Tagged.clean_ok (by intros;contradiction) (by intros;contradiction)
          (Tagged.none_acc env) ok h.read
        obtain ⟨y,z,has,_⟩ := message_value h.decoded member
        rw [kind] at has
        exact (by decide : Tagged.allowed 0 "揭示" ≠ true) (clean _ has _ _ rfl _ _ rfl)
    simp only [changedAt,written,Invariant.items,kept_field ran stable,off,or_false]
  · obtain ⟨_,_,installed⟩ := h.before
    obtain ⟨xs,ps⟩ := KeyDeath.people_at (install_complete full installed)
    have query : Linked program.library "G4.死时全消息" "_单位" triggerMessages := ⟨_,_,rfl,rfl,rfl⟩
    have link : Linked program.library "G4.死时揭示表" "_单位" ((f "revealed").cat triggerReveals) :=
      ⟨_,_,rfl,rfl,rfl⟩
    have read := h.read
    rw [Rule.Source.actual_view h.node,sameE_eq source,unit_call query] at read
    obtain ⟨_,out,next⟩ := patch_at h ran (containsWrite_mem update)
    rw [unit_call link] at out
    exact match_append (entries_now h full before) (victim_list ps) out next
      (victim_msgs ps auth read h.decoded)

def seen (b : Read) (k : String) := b.kind = "揭示" ∧ b.msg.2[1]? = some k

theorem receipt_iff (init : Flow.beginGame program extra j = .ok root)
    (prev : Reach program root s)
    (h : FromStep s n l ms env mid raw old post wire) :
    issued a old k ↔ ∃ b ∈ slice s a ms, seen b k := by
  constructor
  · rintro ⟨m,mem,auth,label,role⟩
    have sent : ("揭示",m.args) ∈ Action.receipts a ms := by
      rw [(Action.published h.decoded h.publish h.published a).1]
      refine List.mem_filter.mpr ⟨List.mem_map.mpr ⟨_,List.mem_map.mpr
        ⟨m,List.mem_filter.mpr ⟨mem,List.contains_iff_mem.mpr auth⟩,rfl⟩,?_⟩,rfl⟩
      rw [label];rfl
    obtain ⟨pre,tail,eq⟩ := List.append_of_mem (List.mem_filter.mp sent).1
    exact ⟨_,(records_iff _ _ _ _).mpr ⟨pre,_,tail,eq,rfl⟩,rfl,role⟩
  · rintro ⟨b,mem,kind,role⟩
    have active : Action.relevant b.msg = true := by
      rw [Action.relevant,show b.msg.1 = "揭示" from kind];rfl
    obtain ⟨_,m,hit,auth,label,eq⟩ := Tagged.receipt init prev h mem active
    rw [label,kind] at eq
    rw [←eq] at role
    exact ⟨m,hit,auth,label.trans kind,role⟩

end MzReport

end Joint.ModuleSupport.Delta
