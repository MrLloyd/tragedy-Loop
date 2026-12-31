import Protagonist.ModuleEndCatalog

/-! 正式 G9 的日历存在量词读取每个原始日期的隐藏键。先把谓词换成
    同一列的公开标题命中，再按 inLoop 与实际公告的双向证明代入。 -/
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


namespace HistoryAt
open Rule.Space
variable {mid post : Snapshot} {wire : V} {j : Lean.Json}
  {num cycle : Nat} {title : String} {rs : List Read}

variable {titles : List String} {test : E} {row : Plan}
def duringDay : E := (f "inLoop").has (v "预定").first

def byTitle (u : State) (titles : List String) : V → Bool
  | .pair (.n num) (.pair (.key _ label) _) =>
    (Invariant.items u.now "inLoop").contains (.n num) && titles.contains label
  | _ => false

theorem test_day (h : AtEnd root vis.seat e u env raw old)
    (init : Start q (d.json r g) root) (ctx : Row) :
    eval judgements (view 80 u) (("预定",day row)::ctx) duringDay =
      .ok (.b ((Invariant.items u.now "inLoop").contains (.n row.1))) := by
  obtain ⟨_,read,ty⟩ := (Invariant.reachable_layout init.1 h.reach).1.1 "inLoop" _ rfl
  obtain ⟨days,rfl,_⟩ := typed_many ty
  change u.now.lookup "inLoop" = some (.many .seq .nat days) at read
  have see : (view 80 u).now.lookup "inLoop" = some (.many .seq .nat days) :=
    (window (by rfl)).trans read
  have first : eval judgements (view 80 u) (("预定",day row)::ctx) (v "预定").first =
      .ok (.n row.1) := by rw [E.first,eval.eq_4,v,eval.eq_2];rfl
  rw [duringDay,E.has,Death.eval_at_bin _ (field_now see) first,Invariant.items,read]
  simp only [Binary.apply,Except.ok.injEq,V.b.injEq]

theorem day_iff (h : AtEnd root vis.seat e u env raw old)
    (dec : Decoded r g cap i d) (init : Start q (d.json r g) root) (rest : Reach Round.program u t)
    (other : q.header.m ≠ "FS") (shape : testsFor k = [anyOf "预定" Casting.calendar (both duringDay test)])
    (byCode : ∀ row ∈ d.ordered, ∀ ctx, eval judgements (view 80 u)
      (("预定",day row)::ctx) test = .ok (.b (titles.contains row.2.1))) :
    RuleHit u k ↔ (observed t q vis).happened e.start.post.cycle titles = true := by
  have read : (view 80 u).now.lookup "calendar" = some (.many .seq dayT (d.ordered.map day)) :=
    (window (by rfl)).trans (held_calendar init dec h.reach)
  have run : eval judgements (view 80 u) (keyed k) (anyOf "预定" Casting.calendar (both duringDay test)) =
      .ok (.b ((d.ordered.map day).any (byTitle u titles))) := by
    refine any_of (by decide) (field_now read) _ ?_
    intro x m
    obtain ⟨row,mem,rfl⟩ := List.mem_map.mp m
    exact and_eval (test_day (row:=row) h init _) (byCode _ mem _)
  rw [hit_bool shape run,at_end h dec init rest other,List.any_eq_true]
  constructor
  · rintro ⟨v,mem,hit⟩
    obtain ⟨⟨num,title,note,key,actor⟩,inside,rfl⟩ := List.mem_map.mp mem
    obtain ⟨held,yes⟩ := Bool.and_eq_true_iff.mp hit
    exact ⟨title,List.contains_iff_mem.mp yes,num,List.contains_iff_mem.mp held,_,_,_,Calendar.read_back inside⟩
  · rintro ⟨title,yes,num,held,note,key,actor,line⟩
    have found : (num,title,note,key,actor) ∈ d.ordered := by
      obtain ⟨left,right,eq,_⟩ := List.lookup_eq_some_iff.mp line
      simp [eq]
    exact ⟨_,List.mem_map_of_mem found,Bool.and_eq_true_iff.mpr
      ⟨List.contains_iff_mem.mpr held,List.contains_iff_mem.mpr yes⟩⟩

theorem known_event (h : AtEnd root vis.seat e u env raw old)
    (dec : Decoded r g cap i d) (init : Start q (d.json r g) root) (rest : Reach Round.program u t)
    (other : q.header.m ≠ "FS")
    (game : (r.m = "AHR" ∧ k = "AHR.R1") ∨ (r.m = "LL" ∧ k = "LL.R4")) :
    RuleHit u k ↔ (observed t q vis).happened e.start.post.cycle
      (if r.m = "AHR" then ["遗失物","遗言"] else ["遗言","代行者"]) = true := by
  let codes := if r.m = "AHR" then ["AHR.E9","AHR.E10"] else ["LL.E10","LL.E2"]
  refine day_iff h dec init rest other
    (test:=(klist "事件" codes).has (dayEvent (v "预定"))) ?_ ?_
  · rcases game with ⟨mode,rfl⟩|⟨mode,rfl⟩ <;> rw [literals] <;> unfold codes <;> rw [mode] <;> rfl
  · rintro ⟨num,title,note,id,actor⟩ mem ctx
    have mode := game.imp And.left And.left
    have ok := pair_codes mode (registered dec mem)
    have read : eval judgements (view 80 u) (("预定",day (num,title,note,id,actor))::ctx)
        (dayEvent (v "预定")) = .ok (.key "事件" id) := by
      simp only [dayEvent,E.first,E.second,eval.eq_4,v,eval.eq_2];rfl
    exact (in_list read codes).trans (congrArg (fun b => Except.ok (V.b b)) ok)

end HistoryAt

end Joint.ModuleSupport.Delta
