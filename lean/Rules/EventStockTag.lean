import Rules.EventStockPlace

/-! 表达中元素来源的独立检查。可检查的标签只用于证明，正式程序仍按原表达求值。 -/
namespace Rule.Ledger
open Casting Deal Deal.Evidence Space.Cost Space.Safety Progress Machine
set_option maxRecDepth 12000
set_option maxHeartbeats 1100000

inductive Mark where
  | any | member | site | kind | rate
  deriving BEq, DecidableEq, Repr

def plain : V → Bool
  | .key s k => s == "种类" && kinds.contains k && k != "护"
  | _ => false
def site : V → Bool
  | .key s z => s == "位置" && boardNames.contains z
  | _ => false
def rate : V → Bool
  | .pair _ (.pair k _) => plain k
  | _ => false
def ValidMark (r : Row) : Mark → V → Prop
  | .any,_ => True
  | .member,x => x ∈ Invariant.entities r
  | .site,x => site x = true
  | .kind,x => plain x = true
  | .rate,x => rate x = true
def literals (xs : List V) :=
  if xs.all plain then Mark.kind
  else if xs.all site then Mark.site
  else if xs.all rate then Mark.rate
  else Mark.any

theorem literal_ok {r xs x} (h : x ∈ xs) : ValidMark r (literals xs) x := by
  unfold literals
  split
  · exact List.all_eq_true.mp (by assumption) _ h
  split
  · exact List.all_eq_true.mp (by assumption) _ h
  split
  · exact List.all_eq_true.mp (by assumption) _ h
  · exact True.intro

def sourceMark : E → Mark
  | .call k (.lit (.b true)) => if k == "G5.生者" then .member else .any
  | .field .now k => if k == "dead" then .member else .any
  | .lit (.many _ _ xs) => literals xs
  | .un (.cast _) x => sourceMark x
  | .fold i a src (.lit (.many .seq _ [])) (.bin .append (.var k) body) =>
    if i != a && k == a then
      match body with
      | .cond _ (.un (.one .seq) (.var n)) (.lit (.many .seq _ [])) =>
        if i == n then sourceMark src else .any
      | _ => sourceMark body
    else .any
  | _ => .any

theorem from_each {lib s env i a src body t out x} (ne : i ≠ a)
    (run : eval lib s env (.fold i a src (.empty .seq t) ((v a).cat body)) = .ok out)
    (seen : Has x out) :
    ∃ rows item prev vs, eval lib s env src = .ok rows ∧ Has item rows ∧
      eval lib s ((i,item)::(a,prev)::env) body = .ok vs ∧ Has x vs := by
  rw [eval.eq_8] at run
  obtain ⟨_,source,rest⟩ := ok_bind run
  split at rest <;> try contradiction
  rw [E.empty,eval.eq_1] at rest
  refine Agree.accumulates (fun result => Has x result → _) ?_ rest ?_ seen
  · rintro ⟨_,_,_,eq,m⟩; cases eq; contradiction
  intro prev y z m previous step here
  rcases Agree.from_cat step here with ⟨_,e,h⟩|⟨_,e,h⟩
  · simp only [v,eval.eq_2,List.lookup_cons,show (a == i) = false by simp [Ne.symm ne],
      beq_self_eq_true,need,Except.ok.injEq] at e
    cases e
    exact previous h
  · exact ⟨_,y,prev,_,source,⟨_,_,_,rfl,m⟩,e,h⟩

theorem source_ok {lib s env e out x} (link : LiveLink lib) (ready : Scope s.now)
    (run : eval lib s env e = .ok out) (mem : Has x out) : ValidMark s.now (sourceMark e) x := by
  induction e using sourceMark.induct generalizing env out with
  | case1 k h =>
    rw [sourceMark,if_pos h]
    rw [beq_iff_eq.mp h] at run
    exact in_play link ready run mem
  | case2 _ h | case4 _ h =>
    rw [sourceMark,if_neg h]
    exact True.intro
  | case3 k h =>
    rw [sourceMark,if_pos h]
    rw [beq_iff_eq.mp h,eval.eq_3,readAt] at run
    obtain ⟨_,_,_,rfl,h⟩ := mem
    apply ready.dead
    rw [Invariant.items,need_hit run]
    exact h
  | case5 =>
    rw [sourceMark]
    rw [eval.eq_1] at run
    cases run
    obtain ⟨_,_,_,eq,h⟩ := mem
    cases eq
    exact literal_ok h
  | case6 _ _ ih =>
    rw [sourceMark]
    obtain ⟨_,src,h⟩ := Source.cast_mem run mem
    exact ih src h
  | case7 i a src t k pass test n ty same ih =>
    rw [sourceMark,if_pos pass,beq_iff_eq.mp same]
    simp only [beq_self_eq_true,if_true]
    simp only [Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at pass
    obtain ⟨ne,rfl⟩ := pass
    rw [← beq_iff_eq.mp same] at run
    obtain ⟨_,y,p,_,e,m,b,h⟩ := from_each (t:=t) ne run mem
    rcases Event.Bound.cond_result b with yes|no
    · rw [eval.eq_4] at yes
      obtain ⟨_,z,c⟩ := ok_bind yes
      simp only [eval.eq_2,List.lookup_cons,beq_self_eq_true,need,Except.ok.injEq] at z
      cases z;cases c
      obtain ⟨_,_,_,eq,m'⟩ := h;cases eq
      cases List.mem_singleton.mp m'
      exact ih e m
    · rw [eval.eq_1] at no;cases no
      obtain ⟨_,_,_,eq,h⟩ := h;cases eq;contradiction
  | case8 _ _ _ _ _ pass _ _ _ ne =>
    rw [sourceMark,if_pos pass]
    simp only [if_neg ne]
    exact True.intro
  | case9 i a src t k body pass notFilter ih =>
    rw [sourceMark.eq_6 _ _ _ _ _ _ notFilter,if_pos pass]
    simp only [Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at pass
    obtain ⟨ne,rfl⟩ := pass
    obtain ⟨_,_,_,_,_,_,b,h⟩ := from_each (t:=t) ne run mem
    exact ih b h
  | case10 _ _ _ _ _ body h =>
    by_cases filt : ∃ test n t, body = .cond test (.un (.one .seq) (.var n)) (.lit (.many .seq t []))
    · obtain ⟨_,_,_,rfl⟩ := filt
      rw [sourceMark,if_neg h]
      exact True.intro
    · rw [sourceMark.eq_6 _ _ _ _ _ _ (fun a b c e => filt ⟨a,b,c,e⟩),if_neg h]
      exact True.intro
  | case11 =>
    rw [sourceMark]
    all_goals first | assumption | exact True.intro

end Rule.Ledger
