import Protagonist.ModuleRoundLive

/-! MZ.R1 与 MZ.R11 从同一次开轮菜单选取至多一个上轮死者。
    即使主、副线同在，也只从菜单中取一项。 -/
namespace Joint.ModuleSupport.Delta.StartRound
open Rule Rule.Machine Rule.Space Rule.Space.Safety Rule.Space.Cost Rule.Casting Rule.Deal
  Rule.Deal.Evidence Rule.Progress Rule.Round Rule.Event.Evidence SlotRelation CastStage Origin
set_option maxRecDepth 25000
set_option maxHeartbeats 2900000

variable {j : Lean.Json} {root s t : State} {a : String} {n : Normal} {l : Label}
  {ms : List Message} {env : Row} {mid post : Snapshot} {raw wire : V}
  {old : List Message} {lib : Library} {snap : Snapshot}
variable {u x : State} {pre tail middle late : List Read} {e : Section} {r : Read}
    {z : Seed} {g : Input} {d : Digits} {cap i : Nat} {q : Query} {v : Joint.View}
open Real Rule.Death
variable {y w : State} {k : String}
variable {xs : List String} {val out : V}


def candidates (e : Section) := e.start.post.living.filter e.start.prior.dead.contains
def mzNeeded (g : Input) (e : Section) :=
  (g.p.y == "MZ.R1" || g.p.x.contains "MZ.R11") &&
    1 < e.start.post.cycle && !(candidates e).isEmpty

theorem OpenInputs.nonempty_rules (h : OpenInputs g e snap xs) :
    rulesAt g ≠ [] ↔ (g.p.y == "MZ.R1" || g.p.x.contains "MZ.R11") = true := by
  obtain ⟨_,sides⟩ := h.side
  have main : (mainSides g).contains (.key "规则" "MZ.R1") = (g.p.y == "MZ.R1") :=
    sides.main_eval (by decide +kernel)
  have extra : (mainSides g).contains (.key "规则" "MZ.R11") = g.p.x.contains "MZ.R11" :=
    sides.side_eval (by decide +kernel)
  simp only [rulesAt,attachedRules,List.filter_cons,List.filter_nil,main,extra]
  cases g.p.y == "MZ.R1" <;> cases g.p.x.contains "MZ.R11" <;> simp

theorem OpenInputs.nonempty_cards (h : OpenInputs g e snap xs) :
    xs.filter (priorCard e) ≠ [] ↔ 1 < e.start.post.cycle ∧ candidates e ≠ [] := by
  by_cases later : 1 < e.start.post.cycle
  · have same := h.same.filter e.start.prior.dead.contains
    unfold priorCard; simp only [decide_eq_true later,Bool.true_and,later,true_and,candidates]
    exact not_congr ⟨fun yes => (yes ▸ same.symm : e.start.post.living.filter
      e.start.prior.dead.contains |>.Perm []).eq_nil,
      fun yes => (yes ▸ same : (xs.filter e.start.prior.dead.contains).Perm []).eq_nil⟩
  · simp [priorCard,later]

theorem OpenInputs.needed (h : OpenInputs g e snap xs) :
    deathRows g e xs ≠ [] ↔ mzNeeded g e = true := by
  have active : deathRows g e xs ≠ [] ↔ rulesAt g ≠ [] ∧ xs.filter (priorCard e) ≠ [] := by
    simp only [deathRows,ne_eq,List.flatMap_eq_nil_iff,List.map_eq_nil_iff]
    constructor
    · exact fun non => ⟨fun none => non (by rw [none];simp),fun none => non (fun _ _ => none)⟩
    · rintro ⟨rules,cards⟩ no
      obtain ⟨_,mem⟩ := List.exists_mem_of_ne_nil _ rules
      exact cards (no _ mem)
  rw [active,h.nonempty_rules,h.nonempty_cards]
  simp [mzNeeded,and_assoc]

theorem OpenInputs.available (h : OpenInputs g e snap xs)
    (m : val ∈ deathRows g e xs) :
    ∃ k ∈ attachedRules, ∃ a ∈ candidates e, val = attachArgs k a := by
  obtain ⟨k,found,more⟩ := List.mem_flatMap.mp m
  obtain ⟨a,seen,eq⟩ := List.mem_map.mp more
  obtain ⟨live,old⟩ := List.mem_filter.mp seen
  exact ⟨_,(List.mem_filter.mp found).1,_,List.mem_filter.mpr
    ⟨h.same.subset live,(Bool.and_eq_true_iff.mp old).2⟩,eq.symm⟩

theorem OpenInputs.empty_test (h : OpenInputs g e snap xs) :
    eval program.library snap env (empty followDeath) = .ok (.b (!(mzNeeded g e))) := by
  rw [Casting.empty,E.eq,eval.eq_5,E.size,eval.eq_4,h.follow,E.n,eval.eq_1]
  change (Except.ok (V.b (V.n (deathRows g e xs).length == .n 0)) : Result V) = _
  simp only [Except.ok.injEq,V.b.injEq]
  apply Bool.eq_iff_iff.mpr
  simpa using not_congr h.needed

theorem OpenInputs.auto (h : OpenInputs g e snap xs)
    (guard : eval program.library snap env (no mustChoose) = .ok (.b true)) :
    mzNeeded g e = false := by
  have off := flip_exact (b := mustChoose) (.inl rfl) guard
  rcases or_cond off with ⟨_,yes⟩|⟨_,no⟩
  · rw [E.b,eval.eq_1] at yes;cases yes
  have none := flip_exact (b := empty followDeath) (.inl rfl) no
  rw [h.empty_test] at none
  simpa using none

end Joint.ModuleSupport.Delta.StartRound
