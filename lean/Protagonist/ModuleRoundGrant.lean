import Protagonist.ModuleRoundOrder

namespace Joint.ModuleSupport.Delta.StartRound
open Rule Rule.Machine Rule.Space Rule.Space.Safety Rule.Space.Cost Rule.Casting Rule.Deal
  Rule.Deal.Evidence Rule.Progress Rule.Round Rule.Event.Evidence SlotRelation CastStage Origin
set_option maxRecDepth 25000
set_option maxHeartbeats 2400000

variable {j : Lean.Json} {root s t : State} {a : String} {n : Normal} {l : Label}
  {ms : List Message} {env : Row} {mid post : Snapshot} {raw wire : V}
  {old : List Message} {lib : Library} {snap : Snapshot}
variable {u x : State} {pre tail middle late : List Read} {e : Section} {r : Read}
  {b c : Bool} {zones : V}


theorem in_tail {card} (h : FromStep s n l ms env mid raw old post wire)
    (init : Flow.beginGame program extra j = .ok root) (prev : Reach program root s)
    (shape : old.filter publicOnly = newMails b c)
    (rows : pre ++ r :: tail = slice s a ms) (kind : r.kind = "盘面")
    (found : (col a old).any (granted card) = true) :
    tail.any (grantRead card) = true := by
  obtain ⟨first,last,eq,quiet⟩ := after_panel h init prev shape
  let p := Received s a
  let i := (visible s a).length
  change pre ++ r :: tail = records p i (col a ms) at rows
  rw [eq,col_append,records_append] at rows
  rcases List.append_eq_append_iff.mp rows.symm with ⟨ys,_,at_⟩|⟨ys,_,at_⟩
  · have inside := List.mem_append_right ys (show r ∈ r :: tail from List.mem_cons_self)
    rw [← at_] at inside
    exact False.elim (no_panel (quiet.col _) inside kind)
  · have sent : (records ((col a first).foldl Panel.step p) (i+(col a first).length)
          (col a (old ++ last))).any (grantRead card) = true := by
      rw [read_any,col_append,List.any_append,found,Bool.true_or]
    have head : grantRead card r = false := by
      unfold Read.kind at kind
      simp [grantRead,granted,kind]
    cases ys with
    | nil =>
      rw [List.nil_append] at at_
      rw [← at_] at sent
      simpa [List.any_cons,head] using sent
    | cons y ys =>
      rw [List.cons_append] at at_
      obtain ⟨_,eq⟩ := List.cons.inj at_
      rw [eq,List.any_append,sent,Bool.or_true]

theorem read_grant (init : Flow.beginGame program extra j = .ok root)
    (safe : Intact root) (h : PhaseSection root t a e s u x pre tail middle late)
    (ok : test e.start = true)
    (step : FromStep s n l ms env mid raw old post wire)
    (shape : old.filter publicOnly = newMails b c)
    (rows : pre ++ e.start :: tail = slice s a ms) (card : String) :
    e.body.any (grantRead card) = (col a old).any (granted card) := by
  have same : e.body.any (grantRead card) = tail.any (grantRead card) := by
    rw [Bool.eq_iff_iff,List.any_eq_true,List.any_eq_true]
    exact exists_congr fun r => and_congr_left fun pos =>
      (remaining init safe h ok).2 r (beq_iff_eq.mp (Bool.and_eq_true_iff.mp pos).1)
  rw [same,Bool.eq_iff_iff]
  constructor
  · rw [← project_any step,← rows,List.any_append,List.any_cons]
    exact fun yes => Bool.or_eq_true_iff.mpr (.inr (Bool.or_eq_true_iff.mpr (.inr yes)))
  exact in_tail step init h.pre shape rows (h.entry.changed
    (by simp) (Bool.and_eq_true_iff.mp ok).1)

theorem grant_step (init : Flow.beginGame program extra j = .ok root)
    (safe : Intact root) (h : PhaseSection root t a e s u x pre tail middle late)
    (ok : test e.start = true) :
    ∃ n l ms env mid raw old post wire pos neg,
      ActualStep s u n l ms ∧ n.node.key = "复原" ∧ FromStep s n l ms env mid raw old post wire ∧
      eval giftLib (Rule.Source.view mid) [("_单位",.b true)] grantConditions = .ok (.pair (.b pos) (.b neg)) ∧
      (e.body.any fun r => r.kind == "授予" && r.msg.2[1]? == some "希望+1") = pos ∧
      (e.body.any fun r => r.kind == "授予" && r.msg.2[1]? == some "绝望+1") = neg := by
  obtain ⟨n,l,ms,act,rows,_,key,_⟩ := source init h.pre safe h.entry ok
  obtain ⟨_,_,_,_,_,_,step⟩ := from_step init h.pre act.norm act.lab act.sent
  have nodes : program.nodes.all (fun n => n.key != "复原" ||
      sameE n.effect.messages (expr "G6.发牌消息")) = true := by decide +kernel
  have check := List.all_eq_true.mp nodes _ step.node
  simp only [key,bne_self_eq_false,Bool.false_or] at check
  have read := step.read
  rw [Rule.Source.actual_view step.node,sameE_eq check] at read
  obtain ⟨pos,neg,ev,sent⟩ := awards read
  have shape := recovered sent step.decoded
  have granted := receiver h.seat shape
  have eq := read_grant init safe h ok step shape rows
  exact ⟨_,_,_,_,_,_,_,_,_,_,_,act,key,step,ev,(eq _).trans granted.1,(eq _).trans granted.2⟩

end Joint.ModuleSupport.Delta.StartRound
