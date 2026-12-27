import Inverse.RecoverPlanOutside

namespace Inverse.RecoverPlan
open Rule Casting Rule.Progress Rule.Space.Cost Rule.Space.Safety Rule.Deal.Evidence
open CastingPlan

set_option maxRecDepth 13000
set_option maxHeartbeats 1800000

variable {r : Row} {cards raw : List V} {ns : List String} {p : Plan} {m : String}

theorem collect_both {lib s env name source t body out}
    (run : eval lib s env (collect name source t body) = .ok out) :
    ∃ a xs ys, eval lib s env source = .ok (.many .seq a xs) ∧ out = .many .seq t ys ∧
      (∀ x ∈ xs, ∃ y ∈ ys, ∃ prev,
        eval lib s ((name,x)::("累计." ++ name,prev)::env) body = .ok y) ∧
      (∀ y ∈ ys, ∃ x ∈ xs, ∃ prev,
        eval lib s ((name,x)::("累计." ++ name,prev)::env) body = .ok y) := by
  obtain ⟨_,_,_,src,eq,fw,bw⟩ := flat_trace run
  refine ⟨_,_,_,src,eq,?_,?_⟩
  · intro x hx
    obtain ⟨vs,⟨prev,k,u,e⟩,sub⟩ := fw _ hx
    rw [E.one,eval.eq_4] at e
    obtain ⟨y,get,mk⟩ := ok_bind e
    cases mk
    exact ⟨y,sub (List.mem_singleton_self _),prev,get⟩
  · intro y hy
    obtain ⟨x,hx,vs,⟨prev,k,u,e⟩,mem⟩ := bw _ hy
    rw [E.one,eval.eq_4] at e
    obtain ⟨_,get,mk⟩ := ok_bind e
    cases mk
    cases List.mem_singleton.mp mem
    exact ⟨x,hx,prev,get⟩

theorem keep_forward {lib s env name source t test xs ys a x}
    (run : eval lib s env (keep name source t test) = .ok (.many .seq t ys))
    (input : eval lib s env source = .ok (.many .seq a xs)) (mem : x ∈ xs)
    (ok : ∀ prev, eval lib s ((name,x)::("累计." ++ name,prev)::env) test = .ok (.b true)) :
    x ∈ ys := by
  obtain ⟨_,_,_,src,eq,fw,_⟩ := flat_trace run
  rw [input] at src
  cases src
  cases eq
  obtain ⟨vs,⟨prev,k,u,e⟩,sub⟩ := fw _ mem
  rw [Death.eval_cond (ok prev),if_pos rfl] at e
  simp [E.one,v,eval.eq_2,eval.eq_4,List.lookup_cons,need,Bind.bind,Except.bind,Unary.apply] at e
  exact sub (by rw [← e.2.2];simp)

abbrev plainRole := V.pair (.key "身份" "平民") (.null roleT)
def Plain (cards : List V) (n : String) : Prop :=
  ∃ u, V.pair (.key "卡" n) (.pair (.just plainRole) u) ∈ cards

abbrev baseWhere := keep "原分配" baseCards castT ((castFace (v "原分配")).eq (.un .just common))
abbrev plainBody := collect "平民项" baseWhere cardT (v "平民项").first
abbrev plainLib := after paramLib "F2.平民"
abbrev copiesLib := after plainLib "F2.复制"

theorem plain_link : Linked paramLib "F2.平民" "_单位" plainBody := ⟨_,_,rfl,rfl,rfl⟩
theorem copies_link : Linked plainLib "F2.复制" "_单位" baseExpr := ⟨_,_,rfl,rfl,rfl⟩

theorem plain_flags (valid : Valid r) (plan : FromRow r m p) (plus : p.m = "BTX+") :
    ∃ target xs, r.lookup "extra.t" = some (optV cardT (V.key "卡") target) ∧
      eval plainLib (validView r) locals plainBody = .ok (.many .seq cardT xs) ∧
      (target = none → xs = []) ∧
      (∀ n, target = some n → V.key "卡" n ∈ xs) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,h,_,rfl⟩ := plan
  change m = "BTX+" at plus
  subst m
  have on : eval paramLib (validView r) locals (moduleIs "BTX+") = .ok (.b true) := by
    simp [moduleIs,E.eq,eval.eq_5,field_now h.modKey,E.key,eval.eq_1,Binary.apply,Bind.bind,
      Except.bind,Pure.pure,Except.pure]
  obtain ⟨u,lookup,ty⟩ := legal_field (k := "extra.t") (t := .opt cardT) valid rfl
  have shape : ∃ t, u = optV cardT (V.key "卡") t := by
    rcases typed_opt ty with rfl|⟨_,rfl,key⟩
    · exact ⟨none,rfl⟩
    obtain ⟨n,rfl⟩ := typed_key key
    exact ⟨some n,rfl⟩
  obtain ⟨t,rfl⟩ := shape
  have need := required (k := "t") (e := both (moduleIs "BTX+") (no (empty commonCards)))
    valid (List.mem_iff_getElem?.mpr ⟨8,rfl⟩) lookup
  rw [both,Death.eval_cond on,if_pos rfl,no,eval.eq_4] at need
  obtain ⟨_,eq,_⟩ := ok_bind need
  rw [empty,E.eq,eval.eq_5] at eq
  obtain ⟨_,len,_⟩ := ok_bind eq
  rw [E.size,eval.eq_4] at len
  obtain ⟨v,ev,_⟩ := ok_bind len
  have body := ev
  rw [commonCards,unit_call plain_link] at body
  obtain ⟨_,_,xs,_,rfl,_⟩ := collect_both body
  refine ⟨t,xs,(visible_lookup (σ := Casting.schema) (pt := 0) (w := .now)
    (k := "extra.t") (t := .opt cardT) rfl r).symm.trans lookup,body,?_,?_⟩
  · rintro rfl
    simpa [empty,E.eq,E.size,E.n,eval.eq_1,eval.eq_4,eval.eq_5,ev,Unary.apply,Binary.apply,
      Bind.bind,Except.bind,Pure.pure,Except.pure] using need
  · rintro n rfl
    have ok := params_pass valid
    unfold paramsOK at ok
    have can := applicable (k := "t") (e := commonCards.has (Casting.get (ex "t") (Casting.card "")))
      lookup (checked_each ok _ (List.mem_iff_getElem?.mpr ⟨7,rfl⟩))
    simpa [Passed,E.has,Casting.get,ex,Casting.card,E.key,eval.eq_1,eval.eq_5,ev,field_now lookup,
      Binary.apply,Bind.bind,Except.bind,Pure.pure,Except.pure,optV,List.contains_iff_mem] using can

theorem plain_members {s xs}
    (ev : eval plainLib s locals plainBody = .ok (.many .seq cardT xs)) :
    ∃ rows, eval copiesLib s locals baseExpr = .ok (.many .seq castT rows) ∧
      ∀ n, V.key "卡" n ∈ xs ↔ Plain rows n := by
  obtain ⟨_,_,_,kept,eq,fw,bw⟩ := collect_both ev
  cases eq
  obtain ⟨_,_,_,base,eq,_,_⟩ := flat_trace kept
  cases eq
  have e := base
  rw [baseCards,unit_call copies_link] at e
  obtain ⟨_,_,rows,_,eq,_⟩ := collect_both e
  cases eq
  refine ⟨_,e,?_⟩
  intro n
  constructor
  · intro mem
    obtain ⟨v0,hm,prev,h⟩ := bw _ mem
    obtain ⟨_,_,pr,src,member,ok⟩ := keep_witness kept ⟨_,_,_,rfl,hm⟩
    rw [base] at src
    cases src
    simp [v,E.first,eval.eq_2,eval.eq_4,List.lookup_cons,need,Unary.apply,Bind.bind,Except.bind] at h
    cases v0 <;> try contradiction
    rename_i a b
    cases h
    obtain ⟨_,left,right⟩ := equal_values ok
    have val : eval plainLib s (("原分配",V.pair (.key "卡" n) b)::("累计." ++ "原分配",pr)::locals)
        (.un .just common) = .ok (.just plainRole) := by
      rw [common,single,E.pair,role,E.key,eval.eq_4,eval.eq_5,eval.eq_1,eval.eq_1];rfl
    have rr := val.symm.trans right
    cases rr
    simp [castFace,v,E.first,E.second,eval.eq_2,eval.eq_4,List.lookup_cons,need,Unary.apply,
      Bind.bind,Except.bind] at left
    cases b <;> try contradiction
    cases left
    exact ⟨_,member⟩
  · rintro ⟨u,hm⟩
    have hx := keep_forward kept base hm (by
      intro prev
      simp [v,E.first,E.second,castFace,E.eq,common,single,role,E.pair,E.key,plainRole,
        eval.eq_1,eval.eq_2,eval.eq_4,eval.eq_5,List.lookup_cons,need,Unary.apply,Binary.apply,
        Bind.bind,Except.bind,Pure.pure,Except.pure])
    obtain ⟨w,hw,prev,h⟩ := fw _ hx
    simp [v,E.first,eval.eq_2,eval.eq_4,List.lookup_cons,need,Unary.apply,Bind.bind,Except.bind] at h
    exact h.symm ▸ hw

end Inverse.RecoverPlan
