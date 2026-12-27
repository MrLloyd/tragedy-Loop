import Space.SafetyWrite
import Space.CostTrace

namespace Rule.Space.Safety
open Machine Control Cost

/-- 非空义务只排除空序列。类型定理 offer_total 独立给出每个表达式的成功值。 -/
def Positive (lib : Library) (view : Snapshot) (x : E) :=
  ∀ t, eval lib view [] x ≠ .ok (.many .seq t [])

def Usable (p : Program) (s : State) (n : Node) :=
  ∀ m d b, bindOffer p.library (restrict p.schema n.point (snapshot s)) [] n.offer =
    .ok (m,d,b) → m ≠ .pick [] ∧ 0 < d.card

def Connections (p : Program) (s : State) (n : Node) :=
  ∀ m d b, bindOffer p.library (restrict p.schema n.point (snapshot s)) [] n.offer =
    .ok (m,d,b) → TotalChoices p s n [] [] d b

def Decided (p : Program) (s : State) (k : String) :=
  ∃ n, guards p s ⟨k,[]⟩ = [n]

def Active (p : Program) (s : State) (n : Node) :=
  n ∈ p.nodes ∧ yes (eval p.library (restrict p.schema n.point (snapshot s)) [] n.guard) = true

theorem active_node {p s k n} (h : guards p s ⟨k,[]⟩ = [n]) :
    n.key = k ∧ Active p s n := by
  obtain ⟨mem,hit⟩ := List.mem_filter.mp
    (show n ∈ guards p s ⟨k,[]⟩ from by rw [h]; simp)
  obtain ⟨row,eq⟩ := List.mem_filter.mp mem
  exact ⟨beq_iff_eq.mp eq,row,hit⟩

theorem by_node {p s k} (verified : verify p = .ok ())
    (full : Complete p.schema (snapshot s)) (pc : s.pc = pcAt k)
    (unique : Decided p s k)
    (mode : ∀ n, n.key = k → Active p s n → Usable p s n)
    (exit : ∀ n, n.key = k → Active p s n → Connections p s n) :
    Progress p s := by
  obtain ⟨n,hit⟩ := unique
  obtain ⟨key,on⟩ := active_node hit
  apply step_progress verified full
  refine ⟨⟨k,[]⟩,[],n,pc,hit,?_⟩
  rintro ⟨m,d,b⟩ mem
  have bound : bindOffer p.library (restrict p.schema n.point (snapshot s)) [] n.offer = .ok (m,d,b) := by
    cases h : bindOffer p.library (restrict p.schema n.point (snapshot s)) [] n.offer <;>
      rw [h] at mem
    · contradiction
    · cases mem; rfl
  obtain ⟨seats,pos⟩ := mode n key on m d b bound
  exact ⟨seats,pos,exit n key on m d b bound⟩

theorem nonempty_people {lib s x v g} (pos : Positive lib s x)
    (run : eval lib s [] x = .ok v) (seatsOk : seats v = .ok g) : g ≠ [] := by
  intro empty
  subst g
  unfold seats at seatsOk
  unfold Machine.keys at seatsOk
  split at seatsOk <;> try contradiction
  rename_i sort xs
  split at seatsOk <;> try contradiction
  cases xs with
  | nil => exact pos _ run
  | cons y ys =>
    simp only [pure_bind,List.mapM_cons] at seatsOk
    obtain ⟨_,_,k⟩ := ok_bind seatsOk
    obtain ⟨_,_,k⟩ := ok_bind k
    cases k

theorem usable_auto {p s n} (shape : n.offer = .auto) : Usable p s n := by
  intro m d b h
  rw [shape] at h
  cases h
  exact ⟨by decide,by decide⟩

theorem usable_draw {p s n x} (shape : n.offer = .draw x)
    (pos : Positive p.library (restrict p.schema n.point (snapshot s)) x) : Usable p s n := by
  intro m d b h
  rw [shape,bindOffer] at h
  obtain ⟨v,q,k⟩ := ok_bind h
  split at k <;> try contradiction
  rename_i t xs
  cases k
  exact ⟨by decide,by simp [Domain.card,List.length_pos_iff,show xs ≠ [] from
    fun e => pos t (by rw [q,e])]⟩

theorem usable_select {p s n who x} (shape : n.offer = .select who x)
    (people : Positive p.library (restrict p.schema n.point (snapshot s)) who)
    (pos : Positive p.library (restrict p.schema n.point (snapshot s)) x) : Usable p s n := by
  intro m d b h
  rw [shape,bindOffer] at h
  obtain ⟨a,whoValue,k⟩ := ok_bind h
  obtain ⟨group,groupValue,k⟩ := ok_bind k
  obtain ⟨v,q,k⟩ := ok_bind k
  split at k <;> try contradiction
  rename_i t xs
  cases k
  exact ⟨fun h => nonempty_people people whoValue groupValue (Mode.pick.inj h),
    by simp [Domain.card,List.length_pos_iff,show xs ≠ [] from fun e => pos t (by rw [q,e])]⟩

theorem usable_words {p s n who x count} (shape : n.offer = .words who count x)
    (people : Positive p.library (restrict p.schema n.point (snapshot s)) who)
    (pos : Positive p.library (restrict p.schema n.point (snapshot s)) x) : Usable p s n := by
  intro m d b h
  rw [shape,bindOffer] at h
  obtain ⟨a,whoValue,k⟩ := ok_bind h
  obtain ⟨group,groupValue,k⟩ := ok_bind k
  obtain ⟨_,_,k⟩ := ok_bind k
  split at k <;> try contradiction
  obtain ⟨v,q,k⟩ := ok_bind k
  split at k <;> try contradiction
  rename_i t xs
  cases k
  exact ⟨fun h => nonempty_people people whoValue groupValue (Mode.pick.inj h),
    Nat.pow_pos (List.length_pos_iff.mpr (show xs ≠ [] from fun e => pos t (by rw [q,e])))⟩

theorem connect {p s n layout} (checked : Checked p n layout)
    (full : Complete p.schema (snapshot s))
    (all : ∀ env, Fits env layout → ExitReady p s n env []) : Connections p s n := by
  intro m d b hit
  obtain ⟨_,_,_,h,admit⟩ := offer_total checked full []
  rw [hit] at h
  cases h
  intro row mem extra ok
  obtain ⟨_,eq,fit⟩ := admit row mem
  rw [eq] at ok
  cases ok
  exact all _ (fit [])

theorem connect_next {p s n b} (one : n.effect.exits = [(.b true,.push b)]) :
    Connections p s n := by
  intro _ _ _ _ _ _ _ _
  refine ⟨.b true,.push b,?_,trivial⟩
  simp [exits,one,E.b,eval.eq_1,yes,Pure.pure,Except.pure]

end Rule.Space.Safety
