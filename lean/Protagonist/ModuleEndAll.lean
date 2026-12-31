import Protagonist.ModuleEndWmResult

/-! 原始授权列中的每一个轮末段，包括任意早停和中断，均保留同一真实地址。
    当前面、日历与初区取同一正式分配；以模块头排除 FS，后者另有独立证明。 -/
namespace Joint.ModuleSupport.Delta
open Rule Rule.Machine CastStage SlotRelation Origins

theorem end_ok {q : Query} {vis : Joint.View} {vs : Target} {r : Seed} {g : Input}
    {cap i : Nat} {d : Digits} {root t : State} {e : Section}
    (cols : q.target = vis :: vs) (dec : Decoded r g cap i d)
    (init : Start q (d.json r g) root) (loaded : ∃ p, Make.loadSlots r.m p = .ok g.p)
    (reach : Reach Round.program root t) (other : q.header.m ≠ "FS")
    (mem : e ∈ (observed t q vis).ends) :
    EndOK (observed t q vis) (exactScope r g d) e := by
  have nonFS : r.m ≠ "FS" := fun h => other ((Calendar.agreement cols init dec).1.symm.trans h)
  rcases located_end init.1 reach (intact_origin dec init) mem with skip|⟨u,env,raw,old,arr,h⟩
  · exact Verdict.before_end skip _ _
  · exact Verdict.verdict h dec init loaded arr other nonFS (Rising.complete h dec init arr other)

end Joint.ModuleSupport.Delta
