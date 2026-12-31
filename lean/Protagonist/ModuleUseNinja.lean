import Protagonist.ModuleUseDisguise

/-! 227 的忍者出口对 207 仍成立。替名只能用于本次活着的忍者本人。 -/
namespace Joint.ModuleSupport.Notice.Use
open Rule Rule.Agree Rule.Source Rule.Space.Cost Rule.Space.Safety Rule.Machine Rule.Deal.Evidence
  Rule.Casting Rule.Friendly Rule.Friendly.Evidence Rule.Friendly.Evidence.Gift
  Rule.Ledger.Friend CastStage SlotRelation
open Rule.Progress (Transit transit)
set_option maxRecDepth 22000
set_option maxHeartbeats 1500000

variable {seed : Seed} {g : Input} {d : Digits} {cap i : Nat} {q : Query}
    {root s t : State} {n : Normal} {l : Label} {ms : List Message}
    {env : Row} {mid post : Snapshot} {raw wire : V} {old : List Message} {m : Message}
    {a k title : String} {u : Read} {lib : Library} {snap : Snapshot}

open Joint.ModuleSupport.Real Rule.Deal Rule.Ledger Joint.ModuleSupport.Origin
variable {p p' : Panel} {r r' : Row} {xs : List V} {key : Key} {z later ps : V}


open Delta
variable {v : Joint.View} {after : State}

theorem ninja_at (init : Start q (d.json seed g) root) (pre : Reach Round.program root s)
    (pc : s.pc = pcAt "忍者替换") :
    eval Round.program.library (Source.view (snapshot s)) [] ninja = .ok (.b true) := by
  obtain ⟨t,_,_,entry⟩ := previous Invariant.installed_verify init.1 pre pc (by decide)
    (node:=Friendly.Evidence.slot 9) rfl rfl
  have hit := guarded entry (g:=both
    (no (both (explicit "妹妹") (no (Casting.empty visibleMenu)))) (both (no (explicit "AI")) ninja)) rfl
  have keep := frame9 entry (pt:=208) (by decide)
  have access : atPoint s 208 = Source.view (snapshot s) :=
    Event.Evidence.same_view (by unfold Event.Evidence.Registered;decide +kernel)
      (by unfold Event.Evidence.Registered;decide +kernel) _
  rw [← access,← sameEval keep (sameAll keep safeHelpers) (show safeTerm ninja = true by decide +kernel)]
  exact (and_yes (and_yes hit).2).2

theorem victim_name {b : String}
    (known : eval lib snap env (param 0) = .ok (.key "文本" a))
    (look : eval lib snap env Friendly.victim = .ok (.key "卡" b))
    (valid : b ∈ characterNames) : a = b := by
  rw [Friendly.victim,Friendly.asCard,Friendly.typed,eval.eq_8] at look
  obtain ⟨rows,_,fold⟩ := ok_bind look
  split at fold <;> try contradiction
  obtain ⟨_,start,fold⟩ := ok_bind fold
  rw [Casting.card,E.key,eval.eq_1] at start
  cases start
  have pred : ∀ x, V.key "卡" b = .key "卡" x → x = "" ∨ a = x := by
    apply Agree.accumulates (fun u => ∀ x, u = V.key "卡" x → x = "" ∨ a = x)
      (fun _ e => .inl (V.key.inj e).2.symm) fold
    intro prev x value _ before next y eq
    rcases Rule.Progress.or_cond next with ⟨yes,who⟩|⟨_,prior⟩
    · rw [Casting.v,eval.eq_2] at who;cases who
      subst x
      obtain ⟨got,identity,needle⟩ := Rule.Progress.equal_values yes
      have named : eval lib snap (("卡名",V.key "卡" y)::("解." ++ "卡名",prev)::env)
          (param 0) = .ok (.key "文本" a) :=
        (SameBatch.omission _ _ "卡名" _ _ _ (by decide +kernel) []).trans
          ((SameBatch.omission _ _ "解.卡名" _ env _ (by decide +kernel) []).trans known)
      rw [named] at needle;cases needle
      rw [Deal.text,eval.eq_4,Casting.v,eval.eq_2] at identity
      cases identity
      exact .inr rfl
    · rw [Casting.v,eval.eq_2] at prior;cases prior
      exact before _ eq
  exact (pred _ rfl).resolve_left fun h => (by decide : "" ∉ characterNames) (h ▸ valid)

theorem disclosed_name {b : String}
    (known : eval lib snap env disclosureName = .ok (.key "文本" a))
    (look : eval lib snap env disclosed = .ok (.key "卡" b))
    (valid : b ∈ characterNames) : a = b := by
  rcases Rule.Progress.or_cond known with ⟨yes,actor⟩|⟨no_,target⟩
  · rw [disclosed,Death.eval_cond yes,if_pos rfl] at look
    rw [Deal.text,Death.eval_at_un _ look] at actor
    cases actor
    rfl
  · rw [disclosed,Death.eval_cond no_,if_neg (by decide)] at look
    exact victim_name target look valid

end Joint.ModuleSupport.Notice.Use
