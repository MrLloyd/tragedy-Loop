import Protagonist.ModuleIncidentSilver

namespace Joint.ModuleSupport.Origin.Incident
open Rule Rule.Machine Rule.Space Rule.Space.Cost Rule.Space.Safety Rule.Progress Rule.Round
  Rule.Casting Rule.Deal Rule.Deal.Evidence Rule.Event.Evidence Delta CastStage SlotRelation
set_option maxRecDepth 24000
set_option maxHeartbeats 2700000
variable {j : Lean.Json} {root s t u x : State} {a : String} {n : Normal} {l : Label}
  {ms : List Message} {env : Row} {mid post : Snapshot} {raw wire : V}
  {old : List Message} {lib : Library} {snap : Snapshot} {pre tail middle late : List Read}
  {e : Section} {r : Read} {z : Seed} {g : Input} {d : Digits} {cap i : Nat}
  {q : Query} {v : Joint.View} {note key actor : String}

open Delta.StartRound
variable {guard : E} {dest : Exit} {k : String} {ctx : Row}

/-! 第七阶段尾不锁 LL 胜利。锁胜读取的阶段来自同一真实旧盘。
    第 41 步的结束标志会实写要求，42、43 均不能消掉已有要求。 -/

open Rule.Friendly.Evidence

def tailPoint (n : Node) := !Letters.pending.contains n.key && Phase.ready n &&
  Agree.containsWrite n.effect.patch "phase" Phase.tailValue

theorem tail_check : program.nodes.all fun n => !seventh.contains n.key ||
    n.key == "进入交替" || stableField n "phase" || tailPoint n := by decide +kernel

theorem tail_result (init : Flow.beginGame program extra j = .ok root) (h : Within root s)
    (tr : Transit s t l n env guard dest) (ok : tailPoint n.node = true) :
    t.now.lookup "phase" = if (Invariant.items s.now "demands").isEmpty then s.now.lookup "phase"
      else some (.key "文本" "轮末") := by
  simp only [tailPoint,Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff,
    List.contains_iff_mem] at ok
  have blank := Letters.vacant_exact init h.prev (Letters.off_tail init h.prev _ tr.pc (fun m => ok.1.1 (List.contains_iff_mem.mpr m)))
  have here := (phase_at (s:=s) tr.mem).trans h.seven
  have wins := (winner_at (s:=s) tr.mem).trans blank
  let snap := view n.node.point s
  let row := env ++ n.env
  have link : Linked program.library "LL.验锁" "阶段名" (lockAt (Casting.v "阶段名")) :=
    ⟨_,_,rfl,rfl,rfl⟩
  have vacant : eval program.library snap row (empty Phase.win) = .ok (.b true) := by
    obtain ⟨entry,tail,hit,tag,body⟩ := link
    have lookup : eval program.library snap row (f "phase") = .ok (.key "文本" "7") := field_now here
    have ready : eval program.library snap row Phase.win = .ok (Letters.seatsOf []) := by
      rw [Phase.win,Death.eval_at_call lookup hit,tag,body]
      have input : eval tail snap [("阶段名",.key "文本" "7")] (Casting.v "阶段名") =
        .ok (.key "文本" "7") := by rw [Casting.v,eval.eq_2];rfl
      have same (x : String) : eval tail snap [("阶段名",.key "文本" "7")]
          ((Casting.v "阶段名").eq (txt x)) = .ok (.b ("7" == x)) := by
        rw [E.eq,eval.eq_5,input,txt,E.key,eval.eq_1]
        change Except.ok (V.b (V.key "文本" "7" == .key "文本" x)) = _
        rw [Death.key_test]
      rw [lockAt,Death.eval_cond (same "6"),if_neg (by decide),Death.eval_cond (same "9"),if_neg (by decide)]
      exact field_now wins
    rw [empty,E.eq,eval.eq_5,E.size,eval.eq_4,ready,E.n,eval.eq_1]
    change Except.ok (V.b (V.n 0 == .n 0)) = _
    rw [beq_self_eq_true]
  obtain ⟨_,old,ty⟩ := (Invariant.reachable_layout init h.prev).1.1 "demands" _ rfl
  obtain ⟨ys,rfl,_⟩ := typed_many ty
  change s.now.lookup "demands" = _ at old
  have look : snap.now.lookup "demands" = some (.many .seq Casting.textT ys) :=
    by
      rw [show snap = Source.view (snapshot s) from Source.actual_view tr.mem _]
      exact (visible_lookup (by rfl) _).trans old
  have dem : eval program.library snap row Stock.anyDemand = .ok (.b (!ys.isEmpty)) := by
    rw [Stock.anyDemand,no,eval.eq_4,empty,E.eq,eval.eq_5,E.size,eval.eq_4,field_now look,E.n,eval.eq_1]
    change Except.ok (V.b (!(V.n ys.length == .n 0))) = _
    simp only [beq_iff_eq,Except.ok.injEq,V.b.injEq,Bool.not_inj]
    apply Bool.eq_iff_iff.mpr
    simp
  rw [tail_fields tr ok.1.2 ok.2 vacant dem,Invariant.items,old]
  cases ys <;> rfl

end Joint.ModuleSupport.Origin.Incident
