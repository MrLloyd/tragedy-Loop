import Space.SafetyValue
namespace Rule.Space.Safety

theorem atom {v t} (ty : v.ty = t) (good : v.valid = true) : Returns (.ok v) t :=
  ⟨_,rfl,ty,good⟩

theorem unary_total {x a op t} (good : Typed x a) (check : Unary.check op a = some t) :
    Returns (op.apply x) t := by
  cases good.1
  cases op with
  | just => cases check; exact ⟨_,rfl,just good⟩
  | one k => cases check; exact ⟨_,rfl,singleton k good⟩
  | range =>
    cases x <;> try contradiction
    cases check
    refine ⟨_,rfl,valid_seq ?_⟩
    intro x hx
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
    exact ⟨rfl,by simp [V.valid]⟩
  | cast k =>
    cases x <;> try contradiction
    cases check
    exact ⟨_,rfl,packed (members good)⟩
  | fst => cases x <;> try contradiction
           cases check
           exact ⟨_,rfl,left good⟩
  | snd => cases x <;> try contradiction
           cases check
           exact ⟨_,rfl,right good⟩
  | text | not | present | len =>
    cases x <;> try contradiction
    all_goals cases check; exact ⟨_,rfl,rfl,by simp [V.valid]⟩

theorem typed_many {x k t} (good : Typed x (.many k t)) :
    ∃ xs, x = .many k t xs ∧ Elements xs t := by
  obtain ⟨e,h⟩ := good
  cases x <;> try contradiction
  rw [V.ty] at e
  cases e
  exact ⟨_,rfl,members ⟨rfl,h⟩⟩

theorem typed_key {x k} (good : Typed x (.key k)) : ∃ y, x = .key k y := by
  cases x <;> obtain ⟨e,_⟩ := good <;> try contradiction
  rw [V.ty] at e
  cases e
  exact ⟨_,rfl⟩

theorem typed_pair {x a b} (good : Typed x (.pair a b)) :
    ∃ y z, x = .pair y z ∧ Typed y a ∧ Typed z b := by
  cases x <;> try exact False.elim (by have h := good.1; contradiction)
  exact ⟨_,_,rfl,left good,right good⟩

theorem typed_nat {x} (good : Typed x .nat) : ∃ n, x = .n n := by
  cases x <;> obtain ⟨e,_⟩ := good <;> try contradiction
  exact ⟨_,rfl⟩

theorem typed_bit {x} (good : Typed x .bit) : ∃ b, x = .b b := by
  cases x <;> obtain ⟨e,_⟩ := good <;> try contradiction
  exact ⟨_,rfl⟩

theorem typed_opt {x t} (good : Typed x (.opt t)) :
    x = .null t ∨ ∃ v, x = .just v ∧ Typed v t := by
  cases x <;> obtain ⟨e,h⟩ := good <;> try contradiction
  · rw [V.ty] at e; cases e; exact .inl rfl
  · rw [V.ty] at e; cases e; rw [V.valid] at h; exact .inr ⟨_,rfl,rfl,h⟩

end Rule.Space.Safety

namespace Rule.Space.Safety

theorem binary_total {x y a b op t} (u : Typed x a) (v : Typed y b)
    (check : Binary.check op a b = some t) : Returns (op.apply x y) t := by
  cases op with
  | pair => cases check; exact ⟨_,rfl,pair u v⟩
  | eq =>
    change (if a == b then some Ty.bit else none) = some t at check
    split at check <;> try contradiction
    cases check
    exact ⟨_,rfl,rfl,by simp [V.valid]⟩
  | joinText =>
    cases a <;> try contradiction
    cases b <;> try contradiction
    simp only [Binary.check, Bool.and_eq_true, beq_iff_eq] at check
    split at check <;> try contradiction
    rename_i h
    obtain ⟨rfl,rfl⟩ := h
    cases check
    obtain ⟨s,rfl⟩ := typed_key u
    obtain ⟨r,rfl⟩ := typed_key v
    exact ⟨_,rfl,rfl,by simp [V.valid]⟩
  | or | and =>
    cases a <;> try contradiction
    cases b <;> try contradiction
    cases check
    obtain ⟨a,rfl⟩ := typed_bit u
    obtain ⟨b,rfl⟩ := typed_bit v
    exact ⟨_,rfl,rfl,by simp [V.valid]⟩
  | lt | le | add | sub | mul =>
    cases a <;> try contradiction
    cases b <;> try contradiction
    cases check
    obtain ⟨a,rfl⟩ := typed_nat u
    obtain ⟨b,rfl⟩ := typed_nat v
    exact ⟨_,rfl,rfl,by simp [V.valid]⟩
  | div | mod =>
    cases a <;> try contradiction
    cases b <;> try contradiction
    cases check
    obtain ⟨a,rfl⟩ := typed_nat u
    obtain ⟨b,rfl⟩ := typed_nat v
    rw [Binary.apply]
    split
    · exact ⟨_,rfl,rfl,by simp [V.valid]⟩
    · exact ⟨_,rfl,just ⟨rfl,by simp [V.valid]⟩⟩
  | append =>
    cases a <;> try contradiction
    change (if Ty.many _ _ == b then some (Ty.many _ _) else none) = some t at check
    split at check <;> try contradiction
    rename_i e
    cases beq_iff_eq.mp e
    cases check
    obtain ⟨xs,rfl,good⟩ := typed_many u
    obtain ⟨ys,rfl,more⟩ := typed_many v
    refine ⟨_,rfl,packed ?_⟩
    intro x hx
    exact (List.mem_append.mp hx).elim (good x) (more x)
  | member | count =>
    cases a <;> try contradiction
    simp only [Binary.check] at check
    split at check <;> try contradiction
    cases check
    obtain ⟨_,rfl,_⟩ := typed_many u
    exact ⟨_,rfl,rfl,by simp [V.valid]⟩
  | index =>
    cases a <;> try contradiction
    rename_i kind ty
    cases kind <;> try contradiction
    cases b <;> try contradiction
    cases check
    obtain ⟨xs,rfl,good⟩ := typed_many u
    obtain ⟨i,rfl⟩ := typed_nat v
    rw [Binary.apply]
    cases e : xs[i]? with
    | none => exact ⟨_,rfl,rfl,by simp [V.valid]⟩
    | some z => exact ⟨_,rfl,just (good z (List.mem_of_getElem? e))⟩
  | getD =>
    cases a <;> try contradiction
    simp only [Binary.check] at check
    split at check <;> try contradiction
    rename_i e
    cases beq_iff_eq.mp e
    cases check
    rcases typed_opt u with rfl|⟨x,rfl,g⟩
    · exact ⟨_,rfl,v⟩
    · exact ⟨_,rfl,g⟩
  | replicate =>
    cases a <;> try contradiction

    cases check
    obtain ⟨i,rfl⟩ := typed_nat u
    cases v.1
    refine ⟨_,rfl,valid_seq ?_⟩
    intro z hz
    exact (List.mem_replicate.mp hz).2 ▸ v

end Rule.Space.Safety
