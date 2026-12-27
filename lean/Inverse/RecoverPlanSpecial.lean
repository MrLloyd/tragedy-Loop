import Inverse.RecoverPlanFilled

namespace Inverse.RecoverPlan
open Rule Casting Rule.Progress Rule.Space.Cost Rule.Space.Safety Rule.Deal.Evidence
open CastingPlan

set_option maxRecDepth 8000
set_option maxHeartbeats 1200000

abbrev copyArg := Casting.get (ex "copy") (Casting.card "")
abbrev copyCheck := every [no (present (castFace assignedCard)), neg copyArg assignedCard.first,
  names.has copyArg]
abbrev outCheck := every [no (present assignedFace.second),
  anyOf "对应身份" identities ((idName (v "对应身份")).eq assignedFace.first),
  no (supplied.has assignedFace.first),
  no (both (moduleIs "BTX+") (assignedFace.first.eq (role "因果残片")))]
abbrev specialCheck := E.cond (assignedCard.first.eq (Casting.card "模仿犯")) copyCheck outCheck
abbrev cardCheck := every [imp (no normalCard) (empty (castSources assignedCard)),
  .cond (Casting.ordinary assignedCard) (present (castFace assignedCard)) specialCheck]

variable {r : Row} {cards raw : List V} {ns : List String}

theorem legal_roster (valid : Valid r) (read : r.lookup "roster" = some (.many .seq castT cards)) :
    (validView r).now.lookup "roster" = some (.many .seq castT cards) ∧ Elements cards castT := by
  have view : (validView r).now.lookup "roster" = some (.many .seq castT cards) :=
    (visible_lookup (σ := Casting.schema) (pt := 0) (w := .now) (k := "roster")
      (t := seqT castT) rfl r).trans read
  obtain ⟨_,ev,ty⟩ := legal_field (k := "roster") (t := seqT castT) valid rfl
  rw [view] at ev
  cases ev
  obtain ⟨xs,eq,g⟩ := typed_many ty
  cases eq
  exact ⟨view,g⟩

theorem allocation_each (valid : Valid r) (read : r.lookup "roster" = some (.many .seq castT cards))
    (ev : eval allocLib (validView r) locals slots = .ok (.many .seq slotT raw)) :
    ∀ row ∈ cards, eval allocLib (validView r) (cardEnv raw row (.b true)) cardCheck =
      .ok (.b true) := by
  have ok := allocation_pass valid
  unfold allocationOK at ok
  rw [eval.eq_7,ev] at ok
  change eval allocLib (validView r) (allocEnv raw)
    (both (allOf "分配卡" roster cardCheck) _) = .ok (.b true) at ok
  obtain ⟨_,_,input,each⟩ := all_witness (checked_both ok).1
  rw [roster,field_now (legal_roster valid read).1] at input
  cases input
  exact each

theorem exact_names {lib} (link : Ledger.NameLink lib) (env : Row)
    (valid : Valid r) (read : r.lookup "roster" = some (.many .seq castT cards)) :
    eval lib (validView r) env names =
      .ok (.many .seq cardT ((cards.map cardName).map (V.key "卡"))) := by
  obtain ⟨view,good⟩ := legal_roster valid read
  rw [Ledger.names_exact link env view good,List.map_map]
  have eq : cards.map Invariant.key = cards.map (V.key "卡" ∘ cardName) := by
    apply List.map_congr_left
    intro c hc
    obtain ⟨_,_,rfl,key,_⟩ := typed_pair (good c hc)
    obtain ⟨_,rfl⟩ := typed_key key
    rfl
  rw [eq]

theorem legal_nodup (valid : Valid r) (read : r.lookup "roster" = some (.many .seq castT cards))
    (order : (cards.map cardName).Perm ns) : ns.Nodup := by
  have ok := Ledger.checked_cast valid
  unfold castOK at ok
  rw [eval.eq_7] at ok
  obtain ⟨_,_,run⟩ := ok_bind ok
  have test := checked_each run _ (List.mem_iff_getElem?.mpr ⟨0,rfl⟩)
  have nd := Ledger.distinct_seq (exact_names Ledger.cast_names _ valid read) test
  exact order.nodup (List.Pairwise.imp (fun _ e => by subst_vars; contradiction)
    (List.pairwise_map.mp nd))

theorem copied (valid : Valid r) (read : r.lookup "roster" = some (.many .seq castT cards))
    (order : (cards.map cardName).Perm ns)
    (ev : eval allocLib (validView r) locals slots = .ok (.many .seq slotT raw)) :
    ∃ copy, r.lookup "extra.copy" = some (optV cardT (V.key "卡") copy) ∧
      CopyChoice ns copy := by
  obtain ⟨u,lookup,ty⟩ := legal_field (k := "extra.copy") (t := .opt cardT) valid rfl
  have shape : ∃ copy, u = optV cardT (V.key "卡") copy := by
    rcases typed_opt ty with rfl|⟨_,rfl,key⟩
    · exact ⟨none,rfl⟩
    · obtain ⟨n,rfl⟩ := typed_key key
      exact ⟨some n,rfl⟩
  obtain ⟨copy,rfl⟩ := shape
  refine ⟨copy,(visible_lookup (σ := Casting.schema) (pt := 0) (w := .now)
    (k := "extra.copy") (t := .opt cardT) rfl r).symm.trans lookup,?_⟩
  have need := required (k := "copy") (e := seen "模仿犯") valid
    (List.mem_iff_getElem?.mpr ⟨1,rfl⟩) lookup
  have paramLink : Ledger.NameLink paramLib := ⟨_,_,rfl,rfl,rfl⟩
  have rel : "模仿犯" ∈ ns ↔ copy.isSome = true := by
    rw [← order.mem_iff]
    simp [seen,E.has,Casting.card,E.key,eval.eq_1,eval.eq_5,exact_names paramLink _ valid read,
      Binary.apply,Bind.bind,Except.bind,Pure.pure,Except.pure] at need
    rw [← need]
    simp [List.contains_iff_mem]
  unfold CopyChoice
  cases copy with
  | none => exact (if_neg (show "模仿犯" ∉ ns by simpa using rel)).mpr rfl
  | some n =>
    have has := rel.mpr rfl
    rw [if_pos has]
    obtain ⟨row,mem,key⟩ := List.mem_map.mp (order.mem_iff.mpr has)
    obtain ⟨tag,tail,rfl,kt,_⟩ := typed_pair ((legal_roster valid read).2 row mem)
    obtain ⟨who,rfl⟩ := typed_key kt
    change who = "模仿犯" at key
    subst who
    have ok := allocation_each valid read ev _ mem
    have test := checked_each ok _ (List.mem_iff_getElem?.mpr ⟨1,rfl⟩)
    rw [Death.eval_cond (is_standard ((legal_roster valid read).2 _ mem) r raw (.b true)),
      if_neg (by simp [cardName,standard])] at test
    have mimic : eval allocLib (validView r)
        (cardEnv raw (.pair (.key "卡" "模仿犯") tail) (.b true))
        (assignedCard.first.eq (Casting.card "模仿犯")) = .ok (.b true) := by
      simp [assignedCard,v,E.first,eval.eq_2,eval.eq_4,cardEnv,List.lookup_cons,Rule.need,
        E.eq,Casting.card,E.key,eval.eq_1,eval.eq_5,Unary.apply,Binary.apply,Bind.bind,
        Except.bind,Pure.pure,Except.pure]
    rw [specialCheck,Death.eval_cond mimic,if_pos rfl] at test
    have value (env : Row) : eval allocLib (validView r) env copyArg = .ok (.key "卡" n) := by
      rw [copyArg,Casting.get,eval.eq_5,ex,field_now (name := "extra." ++ "copy") lookup,
        Casting.card,E.key,eval.eq_1]; rfl
    have ne := checked_each test _ (List.mem_iff_getElem?.mpr ⟨1,rfl⟩)
    have ref := checked_each test _ (List.mem_iff_getElem?.mpr ⟨2,rfl⟩)
    have link : Ledger.NameLink allocLib := ⟨_,_,rfl,rfl,rfl⟩
    simp [E.has,eval.eq_5,exact_names link _ valid read,value,Binary.apply,
      Bind.bind,Except.bind,List.contains_iff_mem] at ref
    simp [neg,no,E.eq,E.first,eval.eq_2,eval.eq_4,eval.eq_5,value,assignedCard,v,
      cardEnv,List.lookup_cons,Rule.need,Unary.apply,Binary.apply,Bind.bind,Except.bind] at ne
    exact ⟨n,order.mem_iff.mp (List.mem_map.mpr ref),ne,rfl⟩

end Inverse.RecoverPlan
