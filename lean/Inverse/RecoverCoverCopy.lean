import Inverse.RecoverCoverFree

namespace Inverse.RecoverPlan
open Rule Casting Rule.Progress Rule.Space.Cost Rule.Space.Safety Rule.Deal.Evidence
open CastingPlan

set_option maxRecDepth 13000
set_option maxHeartbeats 1800000

variable {r : Row} {cards raw : List V} {ns : List String} {p : Plan} {m : String}

abbrev picked := keep "取原卡" roster castT ((E.un .just (v "取原卡").first).eq (ex "copy"))
abbrev mirror := E.pair (v "制作卡").first (Casting.get (nth picked) (v "制作卡")).second
abbrev imitate := (v "制作卡").first.eq (Casting.card "模仿犯")

theorem imitate_test {s : Snapshot} {n env t} :
    eval copiesLib s (("制作卡",.pair (.key "卡" n) t)::env) imitate =
      .ok (.b (n == "模仿犯")) := by
  simp [imitate,v,E.first,E.eq,Casting.card,E.key,eval.eq_1,eval.eq_2,eval.eq_4,
    eval.eq_5,List.lookup_cons,Rule.need,Unary.apply,Binary.apply,Bind.bind,
    Except.bind,Pure.pure,Except.pure]
  rw [Bool.eq_iff_iff]
  simp

theorem original {copy : Option String} {env : Row} {n : String} {u t : V}
    (view : (validView r).now.lookup "roster" = some (.many .seq castT cards))
    (ty : Elements cards castT)
    (copyRead : (validView r).now.lookup "extra.copy" = some (optV cardT (V.key "卡") copy))
    (mem : V.pair (.key "卡" "模仿犯") t ∈ cards)
    (got : eval copiesLib (validView r) (("制作卡",.pair (.key "卡" "模仿犯") t)::env) mirror =
      .ok (.pair (.key "卡" n) (.pair (.just plainRole) u))) :
    Plain cards n ∨ (n = "模仿犯" ∧ ∃ y, Plain cards y ∧ copy = some y) := by
  rw [mirror,E.pair,eval.eq_5] at got
  obtain ⟨k,left,right⟩ := ok_bind got
  obtain ⟨v0,body,mk⟩ := ok_bind right
  cases mk
  simp [E.first,v,eval.eq_2,eval.eq_4,List.lookup_cons,need,Unary.apply,Bind.bind,Except.bind] at left
  subst n
  rw [E.second,eval.eq_4] at body
  obtain ⟨_,get,tail⟩ := ok_bind body
  rw [Casting.get,eval.eq_5] at get
  obtain ⟨_,first,rest⟩ := ok_bind get
  rw [nth,eval.eq_5] at first
  obtain ⟨_,held,idx⟩ := ok_bind first
  obtain ⟨_,_,xs,_,eq,_⟩ := flat_trace held
  subst_vars
  rw [E.n,eval.eq_1] at idx
  simp [v,eval.eq_2,List.lookup_cons,need,Bind.bind,Except.bind] at rest
  cases xs with
  | nil =>
    cases idx
    cases rest
    cases tail
    exact .inl ⟨u,mem⟩
  | cons a l =>
    obtain ⟨_,_,prev,src,hm,h⟩ := keep_witness held ⟨_,_,_,rfl,List.mem_cons_self ..⟩
    rw [roster,field_now view] at src
    cases src
    obtain ⟨_,_,rfl,kt,_⟩ := typed_pair (ty _ hm)
    obtain ⟨y,rfl⟩ := typed_key kt
    cases idx
    cases rest
    cases tail
    refine .inr ⟨rfl,y,⟨u,hm⟩,?_⟩
    obtain ⟨_,lhs,rhs⟩ := equal_values h
    rw [ex,field_now (name := "extra." ++ "copy") copyRead] at rhs
    cases rhs
    simp [E.first,v,eval.eq_2,eval.eq_4,List.lookup_cons,need,Unary.apply,Bind.bind,
      Except.bind] at lhs
    cases copy <;> cases lhs
    rfl

theorem original_iff {copy : Option String} {rs : List V}
    (valid : Valid r) (plan : FromRow r m p)
    (read : r.lookup "roster" = some (.many .seq castT cards))
    (order : (cards.map cardName).Perm ns)
    (ev : eval allocLib (validView r) locals slots = .ok (.many .seq slotT raw))
    (copyRead : r.lookup "extra.copy" = some (optV cardT (V.key "卡") copy))
    (got : eval copiesLib (validView r) locals baseExpr = .ok (.many .seq castT rs))
    (n : String) :
    (Plain cards n → Plain rs n) ∧
    (Plain rs n → Plain cards n ∨ (n = "模仿犯" ∧ ∃ y, Plain cards y ∧ copy = some y)) := by
  obtain ⟨view,ty⟩ := legal_roster valid read
  have seen := (visible_lookup (σ := Casting.schema) (pt := 0) (w := .now)
    (k := "extra.copy") (t := .opt cardT) rfl r).trans copyRead
  obtain ⟨_,_,_,src,eq,fw,bw⟩ := collect_both got
  cases eq
  rw [roster,field_now view] at src
  cases src
  constructor
  · intro h
    have st := plain_standard valid plan read order ev h
    have no : (n == "模仿犯") = false := by
      simp only [standard,Bool.and_eq_true,bne_iff_ne] at st
      exact beq_eq_false_iff_ne.mpr st.1
    obtain ⟨u,hm⟩ := h
    obtain ⟨y,hy,prev,run⟩ := fw _ hm
    rw [Death.eval_cond imitate_test,no,if_neg (by decide)] at run
    simp [v,eval.eq_2,List.lookup_cons,need] at run
    subst y
    exact ⟨u,hy⟩
  · rintro ⟨u,hm⟩
    obtain ⟨x,hx,prev,run⟩ := bw _ hm
    obtain ⟨_,t,rfl,kt,_⟩ := typed_pair (ty _ hx)
    obtain ⟨who,rfl⟩ := typed_key kt
    rw [Death.eval_cond imitate_test] at run
    split at run
    · rename_i h
      have eq := beq_iff_eq.mp h
      subst who
      exact original view ty seen hx run
    · simp [v,eval.eq_2,List.lookup_cons,need] at run
      obtain ⟨rfl,rfl⟩ := run
      exact .inl ⟨u,hx⟩

end Inverse.RecoverPlan
