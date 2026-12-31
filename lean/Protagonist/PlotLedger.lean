import Protagonist.PlotProof

/-! 从真实来源的扣账构造支持路径。账在盘差之前验空，写在盘差之后。
    账可多记角色密、饱和或其他未公开消耗。只要求每个已删额度在原账上有凭据。 -/
namespace Joint.Plot

/-- 对 FS.R6 忽略日期，对主谋保留日期。双方都按真实轮次和实际卡号记账。 -/
def Source.date : Source → Nat → Nat
  | .rumour,_ => 0
  | .master _,d => d

abbrev Ledger := Nat → Nat → Source → Prop

def Recorded (book : Ledger) (k : Source) (l d : Nat) := book l (k.date d) k

def Account (p : Choice) (s : Stock) (book : Ledger) : Prop :=
  ∀ k, 0 < credit k p.start → credit k s = 0 → Recorded book k s.cycle s.day

def Authorized (p : Choice) (g : Gain) : Source → Prop
  | .rumour => p.rumour = true
  | .master a => a ∈ p.holders ∧ canReach p g a = true

def Funds (p : Choice) (gs : List Gain) (book : Ledger) :=
  ∃ es, Path p p.start gs es ∧ Account p ((es.map Edge.after).getLast?.getD p.start) book

theorem Funds.initial (p : Choice) (book : Ledger) : Funds p [] book :=
  ⟨[],.stop _,fun _ pos zero => False.elim (Nat.ne_of_gt pos zero)⟩

theorem Funds.frame {p gs b b'} (h : Funds p gs b)
    (preserve : ∀ l d k, b l d k → b' l d k) : Funds p gs b' := by
  obtain ⟨es,path,ok⟩ := h
  exact ⟨es,path,fun k pos zero => preserve _ _ _ (ok k pos zero)⟩

theorem Funds.exists_path {p gs b} (h : Funds p gs b) :
    ∃ es, Path p p.start gs es := by
  obtain ⟨es,path,_⟩ := h
  exact ⟨es,path⟩

theorem Path.snoc {p s gs es g e} (h : Path p s gs es)
    (edge : Legal p g ((es.map Edge.after).getLast?.getD s) e) :
    Path p s (gs ++ [g]) (es ++ [e]) := by
  induction h with
  | stop => exact .next edge (.stop _)
  | @next _ _ x _ xs first _ ih =>
    apply Path.next first
    apply ih
    cases xs <;> exact edge

theorem Account.refresh_empty {p s b} (h : Account p s b) (g : Gain) (k : Source)
    (pos : 0 < credit k p.start) (zero : credit k (refresh p g s) = 0) :
    Recorded b k g.prior.cycle g.prior.day := by
  cases k with
  | rumour =>
    by_cases l : g.prior.cycle = s.cycle
    · rw [same_period ⟨l,fun ne => False.elim (ne rfl)⟩] at zero
      rw [l]
      exact h _ pos zero
    · have eq : credit .rumour (refresh p g s) = credit .rumour p.start := by
        simp [credit,refresh,l,Choice.start]
      exact False.elim (Nat.ne_of_gt pos (eq.symm.trans zero))
  | master a =>
    by_cases l : g.prior.cycle = s.cycle ∧ g.prior.day = s.day
    · rw [same_period ⟨l.1,fun _ => l.2⟩] at zero
      rw [l.1,l.2]
      exact h _ pos zero
    · have eq : credit (.master a) (refresh p g s) = credit (.master a) p.start := by
        simp [credit,refresh,l,Choice.start]
      exact False.elim (Nat.ne_of_gt pos (eq.symm.trans zero))

theorem Account.issue {p s b g k} (h : Account p s b) (source : Authorized p g k)
    (fresh : ¬ Recorded b k g.prior.cycle g.prior.day) :
    ∃ e, Legal p g s e ∧ e.source = k := by
  have enabled : 0 < credit k p.start := by
    cases k with
    | rumour => simp [credit,Choice.start,show p.rumour = true from source]
    | master a => exact List.count_pos_iff.mpr source.1
  have pos := Nat.pos_of_ne_zero fun eq => fresh (h.refresh_empty g k enabled eq)
  cases k with
  | rumour =>
    have here : (refresh p g s).rumour = true := by
      cases eq : (refresh p g s).rumour <;> simp [credit,eq] at pos ⊢
    exact ⟨_,Or.inl ⟨here,rfl⟩,rfl⟩
  | master a => exact ⟨_,Or.inr ⟨a,List.count_pos_iff.mp pos,source.2,rfl⟩,rfl⟩

/-- 已支付的一笔原始增密转成一条有序支持边。无需下步已发生。 -/
theorem Funds.post {p gs b b' g k} (h : Funds p gs b) (source : Authorized p g k)
    (fresh : ¬ Recorded b k g.prior.cycle g.prior.day)
    (posted : Recorded b' k g.prior.cycle g.prior.day)
    (preserve : ∀ l d x, b l d x → b' l d x) :
    Funds p (gs ++ [g]) b' := by
  obtain ⟨es,path,ok⟩ := h
  obtain ⟨e,edge,id⟩ := ok.issue source fresh
  refine ⟨es ++ [e],path.snoc edge,?_⟩
  simp only [List.map_append,List.map_cons,List.map_nil,List.getLast?_concat,Option.getD_some]
  intro x pos zero
  rw [edge.dates.1,edge.dates.2]
  by_cases same : e.source = x
  · rw [← same,id]
    exact posted
  · have old := edge.pays x
    rw [if_neg same,zero] at old
    exact preserve _ _ _ (ok.refresh_empty g x pos old.symm)

end Joint.Plot
