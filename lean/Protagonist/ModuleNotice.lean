import Protagonist.ModuleBatch

/-! 实收到的身份、放置与 LL 判定的扩域。忍者冒称和模仿犯同面
    仍读取原来的制作槽。 -/
namespace Joint.ModuleSupport
open Support

variable {p q : Scope} {ρ σ : Value} {c : Context} {r : Read}

theorem Transfer.cover (h : Transfer p q ρ σ) (good : Holds ρ p.cover) : Holds σ q.cover := by
  simp only [Scope.cover,h.target] at good ⊢
  cases target : q.target with
  | none => simp [Holds]
  | some a =>
    rw [target] at good
    rw [holds_one] at good ⊢
    exact (h.slot a _ _ (fun _ => rfl)).positive good

private theorem reveal (h : Wider p q) (s : Panel) (a name role : String)
    (yes : reveals p s a name role = true) : reveals q s a name role = true := by
  simp only [reveals,Bool.or_eq_true,Bool.and_eq_true,List.any_eq_true,h.names,h.initial] at yes ⊢
  rcases yes with yes|⟨hit,b,mem,x,old,title⟩
  · exact Or.inl yes
  · exact Or.inr ⟨hit,b,mem,x,h.choices b old,title⟩

def CalendarReads (c : Context) (p q : Scope) (ρ σ : Value) :=
  ∀ d title n, c.header.calendar.lookup d = some (title,n) → Nonempty (DayRead p q ρ σ d title)

theorem Transfer.identity (h : Transfer p q ρ σ) (calendar : CalendarReads c p q ρ σ)
    (good : Holds ρ (identityRows c p r)) : Holds σ (identityRows c q r) := by
  simp only [identityRows,h.mode,h.names,h.plan] at good ⊢
  generalize r.msg = msg at good ⊢
  split at good
  · rename_i a name
    split at good
    · rename_i card
      rw [if_pos card,holds_one]
      rw [holds_one,test_allows] at good
      obtain ⟨x,_,next,first,after⟩ := h.pick a (axis_present (p := p) (ρ := ρ) good.1)
      obtain ⟨y,old,hit⟩ := (role_iff _ _ _ _ _).mp good.2
      have eq : x = y := Option.some.inj (first.symm.trans old)
      subst y
      rw [test_allows]
      exact ⟨next,(role_iff _ _ _ _ _).mpr ⟨x,after,by rw [← h.toWider.current]; exact reveal h.toWider _ _ _ _ hit⟩⟩
    · rename_i card
      rw [if_neg card]
      simpa only [holds_one,guard_allows,h.guard] using good
  · rw [holds_one] at good ⊢
    apply Same.positive _ good
    apply h.role
    intro role
    simp only [Scope.ignores,h.mode,h.plan]
  · split at good
    · rename_i yes
      rw [if_pos yes,holds_one]
      rw [holds_one] at good
      apply Same.positive _ good
      apply h.role
      intro role
      simp only [Scope.ignores,h.mode,h.plan]
    · rename_i skip
      rw [if_neg skip]
      simp [Holds]
  · rw [holds_map] at good ⊢
    intro a mem
    have old := (pair_allows _ _ _ _ _).mp (good _ mem)
    obtain ⟨x,_,valid,first,next⟩ := h.pick "模仿犯" (axis_present (p := p) (ρ := ρ) old.1)
    obtain ⟨y,_,valid',first',next'⟩ := h.pick a (axis_present (p := p) (ρ := ρ) old.2.1)
    unfold SlotAt at first next first' next'
    apply (pair_allows _ _ _ _ _).mpr
    exact ⟨valid,valid',by simpa only [first,next,first',next',Option.any,h.toWider.current] using old.2.2⟩
  · simpa only [holds_one,guard_allows,h.guard] using good
  · simpa only [holds_one,guard_allows,h.guard] using good
  · split at good
    · simp [Holds]
    · rename_i d _
      split at good
      · simp [Holds]
      · rename_i title n found
        obtain ⟨day⟩ := calendar _ _ _ found
        simp only [holds_one,allows_unary,dayAxis,day.before,day.after] at good ⊢
        exact ⟨day.next,good.2⟩
  · simp [Holds]

theorem Transfer.placement (h : Transfer p q ρ σ)
    (good : Holds ρ (placementRows c p r)) : Holds σ (placementRows c q r) := by
  simp only [placementRows,h.mode] at good ⊢
  split at good
  · rename_i skip; rw [if_pos skip]; simp [Holds]
  · rename_i test
    rw [if_neg test]
    simp only [holds_cons,guard_allows,h.guard,holds_map] at good ⊢
    refine ⟨good.1,?_⟩
    intro a mem
    apply Same.positive _ (good.2 _ mem)
    apply h.slot
    intro x
    rw [h.toWider.dealt]

private def keysAt (p : Scope) (b : Panel) :=
  if p.plan.y != "LL.R5" then [] else
    ((qualificationNames p.names).filter fun a => 0 < b.count a "希").map fun a =>
      p.atRole b a (· == "关键人物")

private theorem keys_parallel (h : Transfer p q ρ σ) (b : Panel) :
    Parallel ρ σ (keysAt p b) (keysAt q b) := by
  simp only [keysAt,h.plan,h.names]
  split
  · exact .nil
  · exact .mapped (fun a _ => h.role a b _ _ (fun _ => rfl))

private theorem active_kept (h : Transfer p q ρ σ) {k : String} {base : Bool}
    {xs ys : List Test} (same : Parallel ρ σ xs ys)
    (good : Holds ρ (guardRow k base :: xs.map (·.deny k))) :
    Holds σ (guardRow k base :: ys.map (·.deny k)) := by
  simp only [holds_cons,guard_allows,h.guard] at good ⊢
  exact ⟨good.1,same.deny good.2⟩

theorem same_cases {d : Prop} [Decidable d] {a b a' b' : List Factor}
    (one : Holds ρ a → Holds σ a') (two : Holds ρ b → Holds σ b')
    (good : Holds ρ (if d then a else b)) : Holds σ (if d then a' else b') := by
  by_cases yes : d
  · rw [if_pos yes] at good ⊢; exact one good
  · rw [if_neg yes] at good ⊢; exact two good

theorem empty_rows : Holds σ [] := by simp [Holds]

theorem Transfer.ll (h : Transfer p q ρ σ)
    (good : Holds ρ (LLrows c p r)) : Holds σ (LLrows c q r) := by
  have same := keys_parallel h r.prior
  unfold keysAt at same
  simp only [LLrows,h.mode,h.plan,h.names] at good ⊢
  rw [h.plan,h.names] at same
  refine same_cases (fun _ => empty_rows) ?_ good
  refine same_cases (active_kept h same) ?_
  refine same_cases (same.someRows_kept (h.sources _)) ?_
  refine same_cases ?_ (same_cases (active_kept h same) (fun _ => empty_rows))
  refine same_cases (same.someRows_kept (h.sources _)) ?_
  intro old
  rw [holds_cons,guard_allows,h.guard] at old
  rw [holds_cons,guard_allows]
  exact ⟨old.1,same_cases (fun _ => empty_rows) same.deny old.2⟩

end Joint.ModuleSupport
