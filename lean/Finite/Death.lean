import Rules.DeathScene

namespace Rule.Death
set_option maxRecDepth 4096

theorem reduce_damage (lib : Library) (s : Snapshot) (immune : Bool) (g n : Nat) :
    let t := if immune then 0 else n
    eval lib s [("伤害",.pair (.b immune) (.pair (.n g) (.n n)))] mitigate.body =
      .ok (.pair (.n (min g t)) (.n (t - min g t))) := by
  have hmin (k : Nat) : min g k = g - (g - k) := by omega
  cases immune <;> simp only [mitigate, E.first, E.second, E.pair, E.n, eval,hmin] <;> rfl

theorem damage_conservation (immune : Bool) (g n : Nat) :
    let t := if immune then 0 else n
    let debit := min g t
    debit ≤ g ∧ debit ≤ t ∧ (g-debit) + debit = g ∧ (t-debit) + debit = t := by
  dsimp
  omega

theorem hero_exact (lib : Library) (s : Snapshot) (guarded : Bool) (n : Nat) :
    eval lib s [("判断",.pair (.b guarded) (.n n))] danger.body =
       .ok (.b true) ↔ guarded = false ∧ 0 < n := by
  simp only [danger,E.first,E.second,E.n,eval]
  change Except.ok (V.b (!guarded && decide (0 < n))) = Except.ok (.b true) ↔ _
  simp

def rowOf (r : Nat × V) : V := .pair (.n r.1) r.2
def hits (v : V) (xs : List (Nat × V)) := (xs.map Prod.snd).count v

theorem eval_cond {lib s env t x y b} (h: eval lib s env t = .ok (.b b)) :
  eval lib s env (.cond t x y) = if b then eval lib s env x else eval lib s env y := by
  rw [eval,h]; cases b <;> rfl

private theorem tally_step (lib : Library) (s : Snapshot) (v q : V)
    (r : Nat × V) (a : Nat) :
    eval lib s [("请求",rowOf r), ("重数",.n a), ("求和",.pair q v)] tallyBody =
      .ok (.n (a + if r.2 == v then 1 else 0)) := by
  have ht : eval lib s [("请求",rowOf r), ("重数",.n a), ("求和",.pair q v)]
      (.eq (.second (.var "请求")) (.second (.var "求和"))) = .ok (.b (r.2 == v)) := by
    simp only [E.eq,E.second,eval]
    rfl
  unfold tallyBody
  rw [eval,eval_cond ht]
  cases h : (r.2 == v) <;> simp only [E.n,eval] <;> rfl

private theorem tally_rows (lib : Library) (s : Snapshot) (v q : V)
    (xs : List (Nat × V)) (n : Nat) :
    (xs.map rowOf).foldlM
      (fun r x => eval lib s [("请求",x), ("重数",r), ("求和",.pair q v)] tallyBody)
      (.n n) = .ok (.n (n + hits v xs)) := by
  induction xs generalizing n with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,List.foldlM_cons,tally_step]
    have ht := ih (n + if x.2 == v then 1 else 0)
    have hh : (n + (if x.2 == v then 1 else 0)) + hits v xs = n + hits v (x::xs) := by
      simp only [hits,List.map_cons,List.count_cons]
      omega
    rw [hh] at ht
    exact ht

theorem tally_exact (lib : Library) (s : Snapshot) (v : V) (xs : List (Nat × V)) :
    eval lib s [("求和",.pair (.many .bag requestTy (xs.map rowOf)) v)] countByTarget.body =
      .ok (.n (hits v xs)) := by
  unfold countByTarget
  rw [eval]
  simp only [E.first,E.n,eval]
  simpa using tally_rows lib s v (.many .bag requestTy (xs.map rowOf)) xs 0

theorem tally_perm (lib : Library) (s : Snapshot) (v : V)
    {xs ys : List (Nat × V)} (h : xs.Perm ys) :
    eval lib s [("求和",.pair (.many .bag requestTy (xs.map rowOf)) v)] countByTarget.body =
    eval lib s [("求和",.pair (.many .bag requestTy (ys.map rowOf)) v)] countByTarget.body := by
  rw [tally_exact, tally_exact, hits, hits, (h.map Prod.snd).count_eq v]

end Rule.Death
