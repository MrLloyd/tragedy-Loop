import Protagonist.ModuleEventMeeting
import Protagonist.ModuleRuleFold

/-! 角色事件从 301 中盘非空性回到至少一位实际通过者。
    临时工按同一日历键枚举两个实体，不强求二人都通过。 -/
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

variable {item : Item} {snap : Snapshot}

theorem actor_names (dec : Decoded r g cap i d) (init : Start q (d.json r g) root)
    (line : d.ordered.lookup e.date = some (e.code,note,key,actor)) (single : (Item.mk key actor).crowd = false) :
    actor ∈ characterNames ∧ ∀ x ∈ (Item.mk key actor).names, host x ∈ g.names := by
  have inside := (actor_domain dec line).2
  rw [if_neg (by simp [single])] at inside
  have own : host actor ∈ g.names := by
    have ne : actor ≠ "临时工？" := fun h => (cast dec init).hidden (h ▸ inside)
    simpa [host,ne] using inside
  refine ⟨listed dec init own,?_⟩
  intro x mem
  unfold Item.names at mem
  dsimp only at mem
  split at mem
  · rename_i temp
    rw [beq_iff_eq.mp temp] at inside
    simp at mem
    rcases mem with rfl|rfl <;> exact inside
  · rw [List.mem_singleton.mp mem]
    exact own

theorem EventAt.multiple (h : EventAt snap item) (inside : item.actor ∈ characterNames)
    (lib : Library) (env : Row) :
    eval lib snap env Rule.Event.multiple = .ok (.many .seq cardT (item.names.map (V.key "卡"))) := by
  have temp : eval lib snap env (Casting.card "临时工") = .ok (.key "卡" "临时工") := by
    rw [Casting.card,E.key,eval.eq_1];rfl
  have cond : eval lib snap env (Rule.Event.byCard.eq (Casting.card "临时工")) =
      .ok (.b (item.actor == "临时工")) := by
    rw [E.eq,Death.eval_at_bin _ (h.card inside _ _) temp];simp only [Binary.apply,Death.key_test]
  rw [Rule.Event.multiple,Death.eval_cond cond,Item.names]
  split
  · rw [klist,eval.eq_1];rfl
  · rw [Rule.Event.one,E.one,eval.eq_4,h.card inside];rfl

def eligible (snap : Snapshot) (x : String) (z : V) :=
  eval eligibleLib snap [("候选",V.pair (.key "卡" x) z)] Rule.Event.eligible.body = .ok (.b true)

def candidates :=
  keep "验当事" Rule.Event.multiple cardT
    (.call Rule.Event.eligible.key ((v "验当事").pair (v "区域")))

theorem EventAt.candidate {choice out : V} (h : EventAt snap item)
    (inside : item.actor ∈ characterNames)
    (single : item.crowd = false)
    (run : eval actorLib snap [("区域",choice)] Rule.Event.getActors.body = .ok out) :
    ∃ xs, out = .many .seq cardT xs ∧
      (xs ≠ [] ↔ ∃ x ∈ item.names, eligible snap x choice) := by
  have ordinary := h.collective actorLib [("区域",choice)]
  rw [single] at ordinary
  change eval actorLib snap [("区域",choice)] (E.cond (Rule.Event.crowd Rule.Event.actual)
    Rule.Event.noItems candidates) = _ at run
  rw [Death.eval_cond ordinary,if_neg (by decide)] at run
  unfold candidates at run
  obtain ⟨_,_,xs,_,rfl,_⟩ := Ledger.keep_sublist run
  refine ⟨xs,rfl,?_⟩
  rw [← nonempty_many (k:=.seq) (t:=cardT)]
  have ok {x} : Has x (.many .seq cardT xs) ↔ x ∈ item.names.map (V.key "卡") ∧
      eval actorLib snap [("验当事",x),("区域",choice)]
        (.call Rule.Event.eligible.key ((v "验当事").pair (v "区域"))) = .ok (.b true) :=
    kept (h.multiple inside _ _) (by decide) run
  have link (x : String) : eval actorLib snap [("验当事",V.key "卡" x),("区域",choice)]
      (.call Rule.Event.eligible.key ((v "验当事").pair (v "区域"))) =
      eval eligibleLib snap [("候选",V.pair (.key "卡" x) choice)] Rule.Event.eligible.body := by
    refine Death.eval_at_call ?_ at_eligible
    simp only [E.pair,v,eval.eq_5,eval.eq_2];rfl
  constructor
  · rintro ⟨v,mem⟩
    obtain ⟨m,good⟩ := ok.mp mem
    obtain ⟨x,valid,rfl⟩ := List.mem_map.mp m
    exact ⟨x,valid,(link x).symm.trans good⟩
  · rintro ⟨x,m,found⟩
    exact ⟨_,ok.mpr ⟨List.mem_map_of_mem m,(link x).trans found⟩⟩

theorem Announcement.individual (h : Announcement d root t a e s u n l ms env mid raw old post wire)
    (dec : Decoded r g cap i d) (init : Start q (d.json r g) root)
    (line : d.ordered.lookup e.date = some (e.code,note,key,actor)) (single : (Item.mk key actor).crowd = false) :
    ∃ choice z, (choice = Rule.Event.detectiveOrigin ∨ choice = Flow.x) ∧
      eval Round.program.library (Source.view (snapshot s)) env choice = .ok z ∧
      (e.announced = true ↔ ∃ x ∈ (Item.mk key actor).names, eligible (Source.view (snapshot s)) x z) := by
  have inside := actor_names dec init line single
  have actual := (h.item line).1
  obtain ⟨_,⟨choice,_,options,actors,get⟩,_,whereAt,look⟩ := h.inputs
  obtain ⟨z,arg,run⟩ := called_value at_actors actors
  obtain ⟨xs,rfl,passed⟩ := actual.candidate inside.1 single run
  have no := actual.collective Round.program.library env
  rw [single] at no
  have skip : eval Round.program.library (Source.view (snapshot s)) env Rule.Event.meeting =
      .ok (.b false) := by
    rw [Rule.Event.meeting,both,Death.eval_cond no,if_neg (by decide),E.b,eval.eq_1];rfl
  rw [Death.eval_cond skip,if_neg (by decide),Rule.Event.nowhere,area,E.key,eval.eq_1] at whereAt
  cases whereAt
  have known := V.b.inj (Except.ok.inj (h.actual.symm.trans (passed_exact get look _ _)))
  refine ⟨_,_,options,arg,?_⟩
  rw [known,← passed]
  cases xs <;> simp [boardNames]

end Joint.ModuleSupport.Origin
