import Protagonist.CastFilter

/-! 只给部分字段时的单向求值。已成功读取的值不得改写，缺读绝不等同 null。 -/
namespace Joint.PartialRead
open Rule SlotBridge

def Extends (s t : Snapshot) : Prop :=
  ∀ w k x, readAt s w k = .ok x → readAt t w k = .ok x

theorem liftFold (f g : V → V → Result V)
    (ok : ∀ z x y, f z x = .ok y → g z x = .ok y)
    {xs : List V} {z y : V} (h : xs.foldlM f z = .ok y) :
    xs.foldlM g z = .ok y := by
  induction xs generalizing z with
  | nil => exact h
  | cons x xs ih =>
    rw [List.foldlM_cons,bindOK] at h ⊢
    obtain ⟨b,hx,ht⟩ := h
    exact ⟨b,ok z x b hx,ih ht⟩

theorem expr_aux {s t : Snapshot} (sub : Extends s t) (n : Nat)
    (l : Library) (bound : l.length ≤ n) (ρ : Row) (e : E) (y : V)
    (h : eval l s ρ e = .ok y) : eval l t ρ e = .ok y := by
  induction n using Nat.strongRecOn generalizing l ρ e y with
  | ind n smaller =>
    induction e generalizing ρ y with
    | lit _ | var _ => rw [eval] at h ⊢; exact h
    | field w k => rw [eval] at h ⊢; exact sub w k y h
    | un op e ih =>
      rw [eval,bindOK] at h ⊢
      obtain ⟨x,hx,r⟩ := h
      exact ⟨x,ih _ _ hx,r⟩
    | bin op a b ia ib =>
      rw [eval,bindOK] at h ⊢
      obtain ⟨x,hx,r⟩ := h
      refine ⟨x,ia _ _ hx,?_⟩
      rw [bindOK] at r ⊢
      obtain ⟨v,hv,r⟩ := r
      exact ⟨v,ib _ _ hv,r⟩
    | bind k a b ia ib =>
      rw [eval,bindOK] at h ⊢
      obtain ⟨x,hx,r⟩ := h
      exact ⟨x,ia _ _ hx,ib _ _ r⟩
    | cond a b c ia ib ic =>
      rw [eval,bindOK]
      rcases SlotValid.branch h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
      · exact ⟨_,ia _ _ h₁,ib _ _ h₂⟩
      · exact ⟨_,ia _ _ h₁,ic _ _ h₂⟩
    | fold i k a b c ia ib ic =>
      rw [eval,bindOK] at h ⊢
      obtain ⟨x,hx,r⟩ := h
      refine ⟨x,ia _ _ hx,?_⟩
      cases x <;> try contradiction
      rename_i tag t' xs
      cases tag <;> try contradiction
      dsimp only at r ⊢
      rw [bindOK] at r ⊢
      obtain ⟨z,hz,run⟩ := r
      exact ⟨_,ib _ _ hz,liftFold _ _ (fun _ _ _ => ic _ _) run⟩
    | call k a ia =>
      rw [eval,bindOK] at h ⊢
      obtain ⟨v,hv,run⟩ := h
      refine ⟨v,ia _ _ hv,?_⟩
      split at run
      · rename_i d ds loc
        have result := smaller ds.length (Nat.lt_of_lt_of_le (locate_lt loc) bound)
          ds (Nat.le_refl _) _ _ _ run
        exact result
      · contradiction

theorem success {s t : Snapshot} (sub : Extends s t) {l ρ e y}
    (h : eval l s ρ e = .ok y) : eval l t ρ e = .ok y :=
  expr_aux sub l.length l (Nat.le_refl _) ρ e y h

open CastFilter SlotValid Rule.Casting

theorem allowed {s : Snapshot} {r : Row} (sub : Extends s (view r))
    (legal : Valid r) : allow (tests s) = true := by
  apply (allow_iff _).mpr
  intro x hx
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
  have ok := valid_all legal p hp
  change verdict s p.1 = true
  unfold verdict at *
  cases e : eval rest s [] (expr p.1) with
  | error => rfl
  | ok val =>
    rw [success sub e] at ok
    exact ok

end Joint.PartialRead
