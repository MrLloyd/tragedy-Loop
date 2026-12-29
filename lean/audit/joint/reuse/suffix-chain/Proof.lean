import Protagonist.StepTraversal

namespace Audit.SuffixChain
open Joint.StepReuse Joint.StepReuse.Traversal Rule

variable {o : Owner} {b : Bool} {p : Scope o b}

-- 起表允许已有票。逐键统计真实 newest 中的未中位，不借用 Chain 的存在量词。
def count (k : Key) (t : Trial p) : Nat :=
  (t.newest.filter (fun e => decide (e.1 = k) && e.2.miss)).length

def present (k : Key) (t : Trial p) : Nat :=
  if (lookup t k).isSome then 1 else 0

theorem balance {t u : Trial p} (h : Calls t u) (k : Key) :
    count k u + present k t = count k t + present k u := by
  induction h with
  | nil => rfl
  | seq _ _ ih₁ ih₂ => omega
  | one t a j =>
    unfold present
    rw [afterScope]
    by_cases e : j = k
    · subst j
      cases hx : lookup t k <;> simp [count, request, hx] <;> omega
    · cases hx : lookup t j <;> simp [count, request, hx, e]

-- 插入任意同键请求，之前和之后均可有任意自适应调用。
theorem requested {t u v : Trial p} (k : Key) (a : Address)
    (before : Calls t u) (later : Calls (request u a k).2 v) :
    count k v = count k t + (if (lookup t k).isSome then 0 else 1) := by
  have h := balance (before.seq ((Calls.one u a k).seq later)) k
  have mono {x y : Trial p} (r : Calls x y) : present k x ≤ present k y := by
    induction r with
    | nil => exact Nat.le_refl _
    | seq _ _ i j => exact Nat.le_trans i j
    | one x a j =>
      unfold present
      rw [afterScope]
      by_cases e : j = k
      · subst j
        simp
        split <;> decide
      · simp [e]
  have le := mono later
  unfold present at h le
  rw [afterScope] at le
  simp at le
  cases ht : (lookup t k).isSome <;> cases hv : (lookup v k).isSome <;>
    simp [ht,hv] at h le ⊢ <;> omega

theorem uniqueCut (x y : Row) (r : Suffix.Choice) (h : Suffix.select x y = some r) :
    ∃ d, Suffix.Cut x y r d ∧ ∀ i, Suffix.Cut x y r i → i = d := by
  obtain ⟨d,c⟩ := Suffix.longest x y r h
  exact ⟨d,c,fun i z => Nat.le_antisymm (z.least d c.tail) (c.least i z.tail)⟩

-- 固定父地址与站点，重复标签的不同下标不能合并。
theorem distinctSlot (a : Address) (s : String) (i j u v : Nat) (h : i ≠ j) :
    atSlot a s i u i ≠ atSlot a s j v j := by
  intro e
  have eq := congrArg Address.path e
  simp [atSlot] at eq
  exact h eq.1

end Audit.SuffixChain
