import Rules.DealSafetyRecover
namespace Rule.Deal.Evidence
open Casting Rule.Space Rule.Space.Cost

/-- 逐个对应，在证明中保持序列长度和原始顺序。 -/
inductive Along (R : V → V → Prop) : List V → List V → Prop where
  | nil : Along R [] []
  | cons {x y xs ys} : R x y → Along R xs ys → Along R (x::xs) (y::ys)

theorem Along.forward {R xs ys} (h : Along R xs ys) :
    ∀ x ∈ xs, ∃ y ∈ ys, R x y := by
  induction h with
  | nil => simp
  | @cons a b _ _ r _ ih =>
    intro x mem
    rcases List.mem_cons.mp mem with rfl|tail
    · exact ⟨b,by simp,r⟩
    · obtain ⟨y,m,e⟩ := ih x tail
      exact ⟨y,List.mem_cons_of_mem _ m,e⟩

theorem Along.backward {R xs ys} (h : Along R xs ys) :
    ∀ y ∈ ys, ∃ x ∈ xs, R x y := by
  induction h with
  | nil => simp
  | @cons a b _ _ r _ ih =>
    intro y mem
    rcases List.mem_cons.mp mem with rfl|tail
    · exact ⟨a,by simp,r⟩
    · obtain ⟨x,m,e⟩ := ih y tail
      exact ⟨x,List.mem_cons_of_mem _ m,e⟩

theorem Along.length_eq {R xs ys} (h : Along R xs ys) : xs.length = ys.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem collected_aux {lib s env name body t} {xs ys zs : List V} {R : V → V → Prop}
    (run : xs.foldlM (fun z x => eval lib s ((name,x)::("累计." ++ name,z)::env)
      ((acc name).cat (E.one .seq body))) (.many .seq t zs) = .ok (.many .seq t ys))
    (one : ∀ x ∈ xs, ∀ vs y,
      eval lib s ((name,x)::("累计." ++ name,.many .seq t vs)::env) body = .ok y → R x y) :
    ∃ rest, ys = zs ++ rest ∧ Along R xs rest := by
  induction xs generalizing zs with
  | nil => cases run; exact ⟨[],(List.append_nil _).symm,.nil⟩
  | cons x xs ih =>
    rw [List.foldlM_cons] at run
    obtain ⟨u,step,rest⟩ := ok_bind run
    rw [E.cat,eval.eq_5] at step
    obtain ⟨prior,e,h⟩ := ok_bind step
    have ne : ("累计." ++ name == name) = false := by
      apply Bool.eq_false_iff.mpr
      intro eq
      have z := congrArg String.length (beq_iff_eq.mp eq)
      simp at z
      exact (by decide : "累计.".length ≠ 0) z
    simp only [acc,v,eval.eq_2,List.lookup_cons,ne,beq_self_eq_true,need] at e
    cases e
    obtain ⟨out,single,pair⟩ := ok_bind h
    rw [E.one,eval.eq_4] at single
    obtain ⟨y,hit,mk⟩ := ok_bind single
    cases mk
    cases pair
    obtain ⟨tail,e,proof⟩ := ih (zs := zs ++ [y]) rest (fun a m => one _ (List.mem_cons_of_mem _ m))
    exact ⟨y::tail,by simp [e],.cons (one _ (by simp) _ _ hit) proof⟩

theorem collected {lib s env name body t source a xs ys} {R : V → V → Prop}
    (run : eval lib s env (collect name source t body) = .ok (.many .seq t ys))
    (input : eval lib s env source = .ok (.many .seq a xs))
    (one : ∀ x ∈ xs, ∀ vs y,
      eval lib s ((name,x)::("累计." ++ name,.many .seq t vs)::env) body = .ok y → R x y) :
    Along R xs ys := by
  rw [collect,flat,eval.eq_8,input,E.empty,eval.eq_1] at run
  obtain ⟨rest,eq,proof⟩ := collected_aux (zs := []) run one
  cases eq
  exact proof

end Rule.Deal.Evidence
