import Protagonist.ModulePass

/-! 扩域可能使原来省去的当事人二元表出现。反查旧表生成条件，
    即使旧日历只有一项，也保持该项与同一实际槽的通过关系。 -/
namespace Joint.ModuleSupport
open Support

variable {p q : Scope} {ρ σ : Value} {e : Section} {t : Item}

theorem Wider.opening_kept (h : Wider p q) (yes : opening p e t = true) :
    opening q e t = true := by
  simp only [opening,Bool.and_eq_true,h.mode,h.plan,heroSource] at yes ⊢
  obtain ⟨⟨⟨entry,intro⟩,effect⟩,hero⟩ := yes
  refine ⟨⟨⟨h.entry entry,intro⟩,?_⟩,hero⟩
  by_cases key : (t.key == "MC.E6") = true
  · by_cases atStage : (!e.announced) = true
    · simp [atStage]
    by_cases cat : (t.actor == "黑猫") = true
    · simpa only [atStage,cat,↓reduceIte] using effect
    have code := beq_iff_eq.mp key
    simp only [atStage,cat,code,↓reduceIte,beq_self_eq_true] at effect ⊢
    have notFake : ("MC.E6" == "MZ.E3") = false := by decide
    have notSilver : ("MC.E6" == "MC.E11") = false := by decide
    simp only [notFake,notSilver,Bool.false_eq_true,↓reduceIte,List.all_eq_true,List.any_eq_true,
      Bool.or_eq_true] at effect ⊢
    intro r mem
    obtain ⟨z,m,a,n,yes⟩ := effect r mem
    exact ⟨z,m,a,n,Or.imp_left (Or.imp_right h.possible) yes⟩
  · simpa only [key,↓reduceIte] using effect

private theorem deduplicate {xs : List String} (ys : List String) (a : String) (mem : a ∈ xs ∨ a ∈ ys) :
    a ∈ List.eraseDups.loop xs ys := by
  induction xs generalizing ys with
  | nil => simpa [List.eraseDups.loop] using mem
  | cons x xs ih =>
    rw [List.eraseDups.loop]
    rcases mem with mem|mem
    · rcases List.mem_cons.mp mem with rfl|h
      · split
        · rename_i yes;exact ih _ (Or.inr (List.elem_iff.mp yes))
        · exact ih _ (Or.inr List.mem_cons_self)
      · split <;> exact ih _ (Or.inl h)
    · split
      · exact ih _ (Or.inr mem)
      · exact ih _ (Or.inr (List.mem_cons_of_mem _ mem))

private theorem selected {ts : List Item} {i : String} (m : readItem ts i = some t) : t ∈ ts := by
  unfold readItem at m
  simp only [Bind.bind,Option.bind_eq_some] at m
  obtain ⟨_,_,a⟩ := m
  exact List.mem_of_getElem? a

private def waived (e : Section) (t : Item) (a : String) :=
  t.crowd || !t.names.contains a || (e.announced && t.names.length > 1)

private theorem actor_selected {ts : List Item}
    (good : Holds ρ (actorRows p e ts)) (date : readItem ts (ρ ("预定/" ++ toString e.date)) = some t)
    {a : String} {x : Slot} (live : e.start.prior.live a = true) (face : SlotAt p ρ a x)
    (required : waived e t a ≠ true) :
    p.pass e.start.prior t a (p.current e.start.prior a x) (!e.announced) = e.announced := by
  apply Classical.byContradiction
  intro bad
  have attrs : t.crowd = false ∧ a ∈ t.names ∧ (e.announced && t.names.length > 1) = false := by
    simpa [waived,and_assoc] using Bool.eq_false_iff.mpr required
  have names : a ∈ ((ts.filter (!·.crowd)).flatMap Item.names).eraseDups :=
    deduplicate [] a (Or.inl (List.mem_flatMap.mpr
      ⟨t,List.mem_filter.mpr ⟨selected date,by simp [attrs.1]⟩,attrs.2.1⟩))
  simp only [actorRows,holds_cons,holds_map] at good
  have eligible := good.2 a (List.mem_filter.mpr ⟨names,Bool.and_eq_true_iff.mpr
    ⟨live,List.any_eq_true.mpr ⟨x,axis_read face,List.any_eq_true.mpr
      ⟨t,selected date,Bool.and_eq_true_iff.mpr ⟨List.contains_iff_mem.mpr attrs.2.1,bne_iff_ne.mpr bad⟩⟩⟩⟩⟩)
  have ok := ((pair_allows _ _ _ _ _).mp eligible).2.2
  unfold SlotAt at face
  simp only [dayAxis,date,Option.any,face,Bool.or_eq_true,beq_iff_eq] at ok
  exact bad (ok.resolve_left (by simpa only [waived,Ne,Bool.or_eq_true] using required))

theorem Transfer.actors (h : Transfer p q ρ σ) (day : DayRead p q ρ σ e.date e.code)
    (good : Holds ρ (actorRows p e (items p e.date e.code))) :
    Holds σ (actorRows q e (items q e.date e.code)) := by
  have old := good
  simp only [actorRows,holds_cons,holds_map,allows_unary,dayAxis,day.before,day.after,Option.any]
    at old ⊢
  refine ⟨⟨day.next,h.toWider.opening_kept old.1.2⟩,?_⟩
  intro a mem
  have gate := Bool.and_eq_true_iff.mp (List.mem_filter.mp mem).2
  obtain ⟨_,slot,_⟩ := List.any_eq_true.mp gate.2
  have present : q.options a ≠ [] := List.ne_nil_of_mem slot
  obtain ⟨x,_,valid,first,next⟩ := h.pick a (h.filled a present)
  apply (pair_allows _ _ _ _ _).mpr
  refine ⟨day.next,valid,?_⟩
  unfold SlotAt at next
  simp only [dayAxis,day.after,Option.any,next,Bool.or_eq_true,beq_iff_eq]
  by_cases no : waived e day.t a = true
  · exact Or.inl (by simpa only [waived,Bool.or_eq_true] using no)
  · exact Or.inr (h.toWider.pass_result (actor_selected good day.before gate.1 first no))

end Joint.ModuleSupport
