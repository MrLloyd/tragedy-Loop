import Protagonist.ModuleLetterEntities

namespace Joint.ModuleSupport.Letters
open Rule Rule.Machine Rule.Deal Rule.Deal.Evidence Rule.Space Rule.Space.Cost
  Rule.Space.Safety Rule.Progress Rule.Death SlotRelation CastStage Delta Origin
open Rule.Casting hiding card
set_option maxRecDepth 28000
set_option maxHeartbeats 2200000

variable {s : Seed} {g : Input} {d : Digits} {cap i : Nat} {a : String}
    {q : Query} {root t : State} {snap : Snapshot} {env : Row} {lib : Library}
    {p : Panel} {w : Row} {r : Read}

def cardTest := both (((current (v "压制卡")).eq (role "关键人物")))
    (lt (.n 0) (Stock.count (v "压制卡") "希"))

def cardOff := both ((f "y").eq (rule "LL.R5")) (anyOf "压制卡" entities cardTest)

theorem halt (dec : Decoded s g cap i d) (init : Start q (d.json s g) root)
    (reach : Reach Round.program root t) (b : Real.Board s g d t.now p snap)
    (roster : snap.now.lookup "roster" = t.now.lookup "roster")
    (link : Ledger.Friend.ListLink lib) (env : Row) :
    eval lib snap env cardOff = .ok (.b (off s g d p)) := by
  obtain ⟨xs,read,same⟩ := entity_read dec init reach roster link env
  let test : V → Bool := fun x => match x with
    | .key _ a => keyHope s g d p a
    | _ => false
  have on : eval lib snap env ((f "y").eq (rule "LL.R5")) = .ok (.b (g.p.y == "LL.R5")) := by
    rw [E.eq,eval.eq_5,field_now b.main,rule,E.key,eval.eq_1]
    change Except.ok (V.b (V.key "规则" g.p.y == V.key "规则" "LL.R5")) = _
    simp only [Except.ok.injEq,V.b.injEq]
    exact Bool.eq_iff_iff.mpr (by simp)
  have cards : (xs.map (V.key "卡")).any test =
      (qualificationNames g.names).any (keyHope s g d p) := by
    rw [List.any_map]
    change xs.any (keyHope s g d p) = _
    exact Bool.eq_iff_iff.mpr (by simp only [List.any_eq_true,same])
  rw [cardOff,off,← cards]
  refine Real.and_eval on (any_of (name := "压制卡") (by decide) read test ?_)
  intro x member
  obtain ⟨a,m,rfl⟩ := List.mem_map.mp member
  let ctx := ("压制卡",V.key "卡" a)::("累计." ++ "压制卡",V.b false)::env
  have arg : eval lib snap ctx (v "压制卡") = .ok (.key "卡" a) := by rw [v,eval.eq_2];rfl
  have found := (present b.cast a).mp ((same a).mp m)
  have valid := Real.listed dec init found
  have roleTest : eval lib snap ctx ((current (v "压制卡")).eq (role "关键人物")) =
      .ok (.b (mainRole s g d p a == "关键人物")) := by
    rw [E.eq,eval.eq_5,b.current found valid arg,role,E.key,eval.eq_1]
    change Except.ok (V.b (V.key "身份" (mainRole s g d p a) == V.key "身份" "关键人物")) = _
    simp only [Except.ok.injEq,V.b.injEq]
    exact Bool.eq_iff_iff.mpr (by simp)
  have zero : eval lib snap ctx (.n 0) = .ok (.n 0) := by rw [E.n,eval.eq_1];rfl
  exact Real.and_eval roleTest (eval_at_bin .lt zero (hope_read b valid (.inr rfl) (env:=ctx) rfl))

theorem tail_suppression (dec : Decoded s g cap i d) (init : Start q (d.json s g) root)
    (reach : Reach Round.program root t) (b : Real.Board s g d t.now p snap)
    (roster : snap.now.lookup "roster" = t.now.lookup "roster")
    (link : Ledger.Friend.ListLink lib) (env : Row) :
    eval lib snap env (Finale.suppressedAt Round.eligibilityData) = .ok (.b (off s g d p)) := by
  obtain ⟨_,read,same⟩ := eligibility dec init reach b roster link env
  exact suppressed b.cast (selected_rules b lib env) read same

end Joint.ModuleSupport.Letters
