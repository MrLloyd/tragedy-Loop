import Protagonist.ModuleEndDaily

/-! 蝴蝶效应由 G9 对真实 F1.事件做二重查找。BTX 和 BTX+ 使用的键不同，
    两版都须先取对应配置的事件表，再与当日的隐藏键匹配。 -/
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

def butterflyTest := anyOf "蝶" incidents (both ((incidentTitle (v "蝶")).eq (txt "蝴蝶效应"))
  ((incidentId (v "蝶")).eq (dayEvent (v "预定"))))

def compareTitle (key : String) : V → Bool
  | .pair _ (.pair (.key _ code) (.key _ name)) => name == "蝴蝶效应" && code == key
  | _ => false

theorem compareTitle_iff {m : String} (game : m ≠ "MZ") (valid : k ∈ Make.events m title) :
    ((directory m).map incidentRow).any (compareTitle k) = ["蝴蝶效应"].contains title := by
  obtain ⟨held,id⟩ := official game valid
  apply Bool.eq_iff_iff.mpr
  rw [List.any_eq_true,List.contains_iff_mem,List.mem_singleton]
  constructor
  · rintro ⟨_,mem,yes⟩
    obtain ⟨⟨other,key,label⟩,row,rfl⟩ := List.mem_map.mp mem
    have test : label = "蝴蝶效应" ∧ key = k := by
      simpa only [compareTitle,incidentRow,Bool.and_eq_true,beq_iff_eq] using yes
    obtain ⟨rfl,rfl⟩ := test
    exact id.symm.trans (beq_iff_eq.mp (List.all_eq_true.mp same_titles _ (List.mem_filter.mp row).1))
  · intro eq
    subst title
    refine ⟨_,List.mem_map_of_mem (f:=incidentRow) (List.mem_filter.mpr ⟨held,beq_self_eq_true _⟩),?_⟩
    simp [compareTitle,incidentRow,eq]

theorem butterfly_read (dec : Decoded r g cap i d) (init : Start q (d.json r g) root)
    (reach : Reach Round.program root u) (other : r.m ≠ "MZ")
    {row : Plan} (mem : row ∈ d.ordered) (ctx : Row) :
    eval judgements (view 80 u) (("预定",day row)::ctx) butterflyTest =
      .ok (.b (["蝴蝶效应"].contains row.2.1)) := by
  obtain ⟨num,title,note,key,actor⟩ := row
  have link : incidentLink judgements := ⟨_,_,rfl,rfl,rfl⟩
  have mode := (InitialZone.fields dec init reach).mode
  change _ = Except.ok (V.b (["蝴蝶效应"].contains title))
  rw [← compareTitle_iff other (registered dec mem)]
  refine any_of (by decide) (read_directory link mode _) _ ?_
  intro x m
  obtain ⟨⟨moduleName,code,label⟩,_,rfl⟩ := List.mem_map.mp m
  let here := ("蝶",incidentRow (moduleName,code,label))::("累计." ++ "蝶",V.b false)::
    ("预定",day (num,title,note,key,actor))::ctx
  have literal : eval judgements (view 80 u) here (txt "蝴蝶效应") =
      .ok (.key "文本" "蝴蝶效应") := by rw [txt,E.key,eval.eq_1];rfl
  have labelRead : eval judgements (view 80 u) here (incidentTitle (v "蝶")) =
      .ok (.key "文本" label) := by simp only [incidentTitle,E.second,eval.eq_4,v,eval.eq_2];rfl
  have codeRead : eval judgements (view 80 u) here (incidentId (v "蝶")) =
      .ok (.key "事件" code) := by simp only [incidentId,E.first,E.second,eval.eq_4,v,eval.eq_2];rfl
  have dayRead : eval judgements (view 80 u) here (dayEvent (v "预定")) =
      .ok (.key "事件" key) := by simp only [dayEvent,E.first,E.second,eval.eq_4,v,eval.eq_2];rfl
  exact and_eval (cmp labelRead literal) (cmp codeRead dayRead)

theorem butterfly (h : AtEnd root vis.seat e u env raw old)
    (dec : Decoded r g cap i d) (init : Start q (d.json r g) root) (rest : Reach Round.program u t)
    (other : q.header.m ≠ "FS")
    (game : (r.m = "BTX" ∧ k = "BTX.R3") ∨ (r.m = "BTX+" ∧ k = "BTX+.R3")) :
    RuleHit u k ↔ (observed t q vis).happened e.start.post.cycle ["蝴蝶效应"] = true := by
  refine day_iff h dec init rest other (test:=butterflyTest) ?_ ?_
  · rcases game with ⟨_,rfl⟩|⟨_,rfl⟩ <;> rw [literals] <;> rfl
  · intro row mem ctx
    apply butterfly_read dec init h.reach _ mem
    rcases game with ⟨mode,_⟩|⟨mode,_⟩ <;> rw [mode] <;> decide

theorem history_match (h : AtEnd root vis.seat e u env raw old)
    (dec : Decoded r g cap i d) (init : Start q (d.json r g) root) (rest : Reach Round.program u t)
    (other : q.header.m ≠ "FS") (side : RuleSide r.m k true) (wanted : k ∈ historical) :
    Matches u (observed t q vis) r g d e k := by
  rcases cases_for side wanted with mode|mode|mode
  · have eq := butterfly h dec init rest other (.inl mode)
    rw [mode.2] at eq ⊢
    exact match_public rfl rfl eq
  · have eq := butterfly h dec init rest other (.inr mode)
    rw [mode.2] at eq ⊢
    exact match_public rfl rfl eq
  · have eq := known_event h dec init rest other mode
    rcases mode with ⟨key,rfl⟩|⟨key,rfl⟩ <;> rw [key] at eq <;> exact match_public rfl rfl eq

end HistoryAt

end Joint.ModuleSupport.Delta
