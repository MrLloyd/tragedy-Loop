import Rules.ProgressRevisitReturn
import Rules.ProgressPayment
import Rules.ProgressHostReturn
import Rules.ProgressOrdinal
import Rules.FriendlyGiftSibling

namespace Rule.Progress
open Space Safety Cost Machine
open Friendly.Evidence (giftRank sibling_ne)
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

/-- 只在证明中使用。轮初附身及决战各有自己的剩余数；第五阶段先比较任意能力，
再比较友好。第六阶段直接比较友好，第九阶段只需任意能力数。 -/
noncomputable def accountBudget (s : State) : Quota :=
  let k := match s.pc with | .live (.run f) _ => f.address | _ => ""
  if k == "轮初任意" then (hostLeft s,0,0,0)
  else if k == "答题" then (Finale.Answers.countLeft s,0,0,0)
  else if k == "六友好" then (0,giftRank s)
  else if k == "五任意" then (actLeft s,giftRank s)
  else (actLeft s,0,0,0)

theorem accounts {c first}
    (verified : verify Round.program = .ok ())
    (init : Flow.beginGame Round.program Round.extra c = .ok first)
    (within : ∀ s, Reach Round.program first s → Within s) :
    Accounts first accountBudget := by
  intro s m t l k j reach src _ edge mid leg dest cycle
  have raw := (reviewStep_iff.mp edge).1
  simp only [returns,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at cycle
  simp only [accountBudget,src,dest,pcAt]
  rcases cycle with ((⟨rfl,rfl⟩|⟨rfl,rfl⟩)|⟨either,rfl⟩)|⟨stages,target⟩
  · exact Prod.Lex.left _ _ (host_drop verified init reach src raw mid leg dest)
  · exact Prod.Lex.left _ _ (answer_drop verified init reach raw mid leg dest)
  · have lower := act_decrease verified init reach (within s reach) src
      (by simp [either]) raw mid leg dest
    rcases either with rfl|rfl <;> exact Prod.Lex.left _ _ lower
  · have lower := Friendly.Evidence.Gift.gift_drop verified init reach src
      (by simp [returnsTo,stages]) edge mid target leg dest
    rcases stages with rfl|rfl
    · rw [act_retained verified init reach src raw mid target leg dest]
      exact Prod.Lex.right _ lower
    · exact Prod.Lex.right _ lower

theorem accessible_within {c first s}
    (verified : verify Round.program = .ok ())
    (init : Flow.beginGame Round.program Round.extra c = .ok first)
    (within : ∀ s, Reach Round.program first s → Within s)
    (reach : Reach Round.program first s) : Safe s :=
  effective_accessible verified init (fun reached pc edge leg => sibling_ne verified init reached pc edge leg)
    reach (reduces verified init (accounts verified init within))

end Rule.Progress
