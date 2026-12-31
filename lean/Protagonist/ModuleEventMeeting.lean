import Protagonist.ModuleEventCrowd

/-! 群体事件真实 301 的发生与未发生都推出 entryOK。
    大人物选区仅参与角色事件，群体事件的选择值原样传入空域。 -/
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

def actorLib := Progress.after Round.program.library Rule.Event.getActors.key
def eligibleLib := Progress.after actorLib Rule.Event.eligible.key

theorem at_actors :
    locate Rule.Event.getActors.key Round.program.library = some (Rule.Event.getActors,actorLib) := rfl

theorem at_eligible :
    locate Rule.Event.eligible.key actorLib = some (Rule.Event.eligible,eligibleLib) := rfl

theorem called_value {lib inner k src out node}
    (atKey : locate k lib = some (node,inner))
    (run : eval lib mid env (E.call k src) = .ok out) :
    ∃ v, eval lib mid env src = .ok v ∧ eval inner mid [(node.arg,v)] node.body = .ok out := by
  rw [eval.eq_9] at run
  obtain ⟨v,get,rest⟩ := ok_bind run
  rw [atKey] at rest
  exact ⟨v,get,rest⟩

theorem passed_exact {xs : List V} {z : String}
    (actors : (Source.view mid).now.lookup "eventActors" = some (.many .seq cardT xs))
    (zone : (Source.view mid).now.lookup "actorZone" = some (.key "区域" z))
    (lib : Library) (env : Row) :
    eval lib (Source.view mid) env Rule.Event.passed =
      .ok (.b (!xs.isEmpty || boardNames.contains z)) := by
  refine or_eval ?_ ?_
  · rw [no,empty,E.eq,E.size,eval.eq_4,eval.eq_5,eval.eq_4,Rule.Event.actors,field_now actors,E.n,eval.eq_1]
    change Except.ok (V.b (!(V.n xs.length == .n 0))) = _
    simp only [Except.ok.injEq,V.b.injEq]
    apply Bool.eq_iff_iff.mpr
    simp
  · have boards : eval lib (Source.view mid) env Deal.boards =
        .ok (.many .seq areaT (boardNames.map (V.key "区域"))) := by rw [Deal.boards,eval.eq_1];rfl
    rw [E.has,Rule.Event.actorZone,Death.eval_at_bin _ boards (field_now zone)]
    simp only [Binary.apply,Except.ok.injEq,V.b.injEq]
    apply Bool.eq_iff_iff.mpr
    simp

theorem Announcement.group (h : Announcement d root t a e s u n l ms env mid raw old post wire)
    (dec : Decoded r g cap i d) (init : Start q (d.json r g) root)
    (line : d.ordered.lookup e.date = some (e.code,note,key,actor)) (group : (Item.mk key actor).crowd = true) :
    entryOK (exactScope r g d) e ⟨key,actor⟩ = true := by
  let item := Item.mk key actor
  let snap := Source.view (snapshot s)
  have inside := (actor_domain dec line).2
  rw [if_pos group] at inside
  have actual := (h.item line).1
  obtain ⟨_,⟨_,_,_,actors,get⟩,_,whereAt,look⟩ := h.inputs
  obtain ⟨z,_,run⟩ := called_value at_actors actors
  have cleared := actual.collective actorLib [("区域",z)]
  rw [group] at cleared
  change eval actorLib snap [("区域",z)] (E.cond (Rule.Event.crowd Rule.Event.actual)
    Rule.Event.noItems _) = _ at run
  rw [Death.eval_cond cleared,if_pos rfl,Rule.Event.noItems,E.empty,eval.eq_1] at run
  cases run
  have trigger := actual.meeting (h.at_board dec init) inside
    (Position.reachable_position init.1 h.pre) group Round.program.library env
  rw [Death.eval_cond trigger] at whereAt
  rw [entryOK,if_pos group,beq_iff_eq]
  split at whereAt
  · rename_i yes
    cases Except.ok.inj ((actual.zone inside _ _).symm.trans whereAt)
    have passed := passed_exact get look Round.program.library env
    rw [List.contains_iff_mem.mpr inside] at passed
    rw [yes]
    exact V.b.inj (Except.ok.inj (passed.symm.trans h.actual))
  · rename_i no
    rw [Rule.Event.nowhere,area,E.key,eval.eq_1] at whereAt
    cases whereAt
    rw [Bool.eq_false_iff.mpr no]
    exact V.b.inj (Except.ok.inj ((passed_exact get look _ _).symm.trans h.actual))

end Joint.ModuleSupport.Origin
