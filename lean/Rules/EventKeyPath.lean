import Rules.AgreeEvent
import Rules.EventProgressRoutes

/-! 沿选择表的投影，核验每个生成值的来源。投影对袋、序列的重复项逐一成立。
    聚合的初值和每次追加均需通过相同检查。 -/
namespace Rule.Source
open Casting Space.Cost Space.Safety Deal.Evidence Agree

def InPath (P : V → Prop) : List Way → V → Prop
  | [],x => P x
  | .each :: ds,x => ∀ a, Has a x → InPath P ds a
  | .left :: ds,x => ∀ a b, x = .pair a b → InPath P ds a
  | .right :: ds,x => ∀ a b, x = .pair a b → InPath P ds b

def inspect (leaf : E → List Way → Bool) : E → List Way → Bool
  | .lit (.many _ _ []),.each::_ => true
  | .cond _ a b,path => inspect leaf a path && inspect leaf b path
  | .un (.one _) x,.each::ds => inspect leaf x ds
  | .un (.cast _) x,.each::ds => inspect leaf x (.each::ds)
  | .bin .pair a _,.left::ds => inspect leaf a ds
  | .bin .pair _ b,.right::ds => inspect leaf b ds
  | .bin .append a b,.each::ds => inspect leaf a (.each::ds) && inspect leaf b (.each::ds)
  | .fold i a _ init (.bin .append (.var k) term),.each::ds =>
    i != a && k == a && i != "当事序" && a != "当事序" &&
      inspect leaf init (.each::ds) && inspect leaf term (.each::ds)
  | e,path => leaf e path

theorem inspect_ok {leaf e ds lib s} {P : V → Prop} {valid : Row → Prop}
    (frozen : ∀ i a, i ≠ "当事序" → a ≠ "当事序" → ∀ x y env, valid env →
      valid ((i,x)::(a,y)::env))
    (base : ∀ env, valid env → ∀ arg path, leaf arg path = true →
      ∀ value, eval lib s env arg = .ok value → InPath P path value)
    (shape : inspect leaf e ds = true)
    {env out} (allowed : valid env) (run : eval lib s env e = .ok out) : InPath P ds out := by
  induction e,ds using inspect.induct generalizing env out with
  | case1 =>
    rw [eval.eq_1] at run
    cases run
    rintro x ⟨_,_,_,eq,h⟩
    cases eq
    contradiction
  | case2 _ a b path ia ib =>
    rw [inspect,Bool.and_eq_true] at shape
    rcases Event.Bound.cond_result run with yes | no
    · exact ia shape.1 allowed yes
    · exact ib shape.2 allowed no
  | case3 _ x path ih =>
    rw [inspect] at shape
    rw [eval.eq_4] at run
    obtain ⟨v,h,result⟩ := ok_bind run
    cases result
    rintro y ⟨_,_,_,eq,mem⟩
    cases eq
    cases List.mem_singleton.mp mem
    exact ih shape allowed h
  | case4 _ x path ih =>
    rw [inspect] at shape
    rw [eval.eq_4] at run
    obtain ⟨v,h,result⟩ := ok_bind run
    cases v <;> try contradiction
    rename_i k t xs
    cases result
    rintro y ⟨_,_,_,eq,mem⟩
    cases eq
    apply ih shape allowed h y
    refine ⟨_,_,_,rfl,?_⟩
    rename_i kind
    cases kind <;> simpa [arrange] using mem
  | case5 a _ _ ih =>
    rw [inspect] at shape
    obtain ⟨_,_,eq,_,rfl⟩ := Event.Routes.pair_run run
    rintro x y eq'
    cases eq'
    exact ih shape allowed eq
  | case6 _ b _ ih =>
    rw [inspect] at shape
    obtain ⟨_,_,_,eq,rfl⟩ := Event.Routes.pair_run run
    rintro x y eq'
    cases eq'
    exact ih shape allowed eq
  | case7 _ _ _ ia ib =>
    rw [inspect,Bool.and_eq_true] at shape
    intro x m
    rcases from_cat run m with ⟨_,h,hit⟩ | ⟨_,h,hit⟩
    · exact ia shape.1 allowed h x hit
    · exact ib shape.2 allowed h x hit
  | case8 i a _ init k term path ii it =>
    simp only [inspect,Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at shape
    obtain ⟨⟨⟨⟨⟨diff,rfl⟩,iok⟩,aok⟩,start⟩,step⟩ := shape
    rw [eval.eq_8] at run
    obtain ⟨v,_,r⟩ := ok_bind run
    split at r <;> try contradiction
    obtain ⟨_,begun,loop⟩ := ok_bind r
    refine accumulates (InPath P (.each :: path)) (ii start allowed begun) loop ?_
    intro u x v _ known made z mem
    rcases from_cat made mem with ⟨_,old,hit⟩|⟨_,added,hit⟩
    · simp only [eval.eq_2,List.lookup_cons,show (k == i) = false by simp [Ne.symm diff],
        beq_self_eq_true,need,Except.ok.injEq] at old
      cases old
      exact known z hit
    · exact it step (frozen _ _ iok aok _ _ _ allowed) added z hit
  | case9 arg path _ =>
    apply base _ allowed arg path _ _ run
    rw [inspect] at shape
    exact shape
    all_goals assumption

end Rule.Source
