import Rules.EventStockCheck
import Rules.ProgressSplit

/-! G3、G12。对五强制和任意能力，用同一关系描述已选结果中的加扣两列。
    无护新增与有原格正量见证的单枚转移分别处理。 -/
namespace Rule.Ledger.Power
open Casting Deal Deal.Evidence Space.Cost Space.Safety Progress Machine Round
set_option maxRecDepth 18000
set_option maxHeartbeats 1700000

def Issue (r : Row) (old : List Count) (plus minus : V) :=
  Certified r plus ∨ ∃ p z k, V.key "位置" p ∈ Invariant.entityPlaces r ∧ k ∈ Ledger.kinds ∧
    0 < measure (z,k) old ∧ plus = cells [((p,k),1)] ∧ minus = cells [((z,k),1)]

def Payload (r : Row) (old : List Count) (out : V) :=
  ∀ plus minus extra, out = .pair plus (.pair minus extra) → Issue r old plus minus
def Item (r : Row) (old : List Count) (out : V) :=
  ∀ head tags data, out = .pair head (.pair tags data) → Payload r old data
def Entries (r : Row) (old : List Count) (out : V) := ∀ x, Has x out → Item r old x
def Factors (r : Row) (old : List Count) (out : V) := ∀ x, Has x out → Entries r old x

theorem no_weight {r xs} (h : Certified r (cells xs)) : weight xs = 0 := by
  apply zero_weight
  intro z
  apply absent
  intro member
  obtain ⟨x,m,eq⟩ := List.mem_map.mp member
  exact (certified_row h x m).2 (congrArg Prod.snd eq)

theorem legal_credit {r old} {u : Slip} (h : Issue r old (cells u.credit) (cells u.debit)) :
    ∀ x ∈ u.credit, withinDomain (Invariant.entityPlaces r) x.1 := by
  rcases h with h|⟨p,_,k,inPlay,ok,_,same,_⟩
  · exact fun x m => (certified_row h x m).1
  · rw [injective.mp same]
    intro x m
    cases List.mem_singleton.mp m
    exact ⟨ok,.inl inPlay⟩

theorem weight_cat (xs ys) : weight (xs ++ ys) = weight xs + weight ys := by
  induction xs with
  | nil => simp [weight]
  | cons x xs ih => simp only [List.cons_append,weight,ih,Nat.add_assoc]

/-- 每一笔被准许的护卫转入都对应原盘唯一所在格的一笔扣除，
    原格超额时全部同格转入均为零。 -/
theorem controlled {r old out z} (permitted : Ledger.permits z old) (us : List Slip)
    (h : ∀ u ∈ us, Issue r old (cells u.credit) (cells u.debit)) :
    weight (us.flatMap (accepted old out)) ≤ measure (guardAt z) (debits us) ∧
    (0 < weight (us.flatMap (accepted old out)) → measure (guardAt z) out ≤ measure (guardAt z) old) := by
  induction us with
  | nil => simp [weight]
  | cons u us ih =>
    have one := h u (List.mem_cons_self ..)
    obtain ⟨tail,ifPos⟩ := ih (fun v m => h v (List.mem_cons_of_mem _ m))
    rw [List.flatMap_cons,weight_cat,show debits (u::us) = u.debit ++ debits us from rfl,Ledger.append]
    by_cases active : 0 < weight (accepted old out u)
    · rw [accepted] at active
      split at active <;> try contradiction
      rename_i withinCap
      rcases one with plain|⟨p,q,k,_,_,available,credit,debit⟩
      · rw [no_weight plain] at active; contradiction
      have inc := injective.mp credit
      have dec := injective.mp debit
      have kind : k = "护" := by
        apply Classical.byContradiction
        intro no
        simp [inc,weight,no] at active
      subst k
      have home : q = z := by
        have held := permitted q
        change 0 < measure (guardAt q) old at available
        split at held <;> first | assumption | omega
      subst q
      have paid : measure (guardAt z) out ≤ measure (guardAt z) old :=
        of_decide_eq_true (List.all_eq_true.mp withinCap ((z,"护"),1) (by rw [dec];simp))
      refine ⟨?_,fun _ => paid⟩
      rw [accepted,if_pos withinCap,inc,dec]
      exact Nat.add_le_add (by simp [weight,measure,guardAt]) tail
    · rw [Nat.eq_zero_of_not_pos active,Nat.zero_add]
      exact ⟨Nat.le_trans tail (Nat.le_add_left ..),ifPos⟩

theorem forced_requests {r old us} (one : weight old ≤ 1)
    (h : ∀ u ∈ us, Issue r old (cells u.credit) (cells u.debit)) :
    Requests (Invariant.entityPlaces r) ⟨old,debits us,credits old us⟩ := by
  constructor
  · intro x m
    obtain ⟨u,mem,credit⟩ := List.mem_flatMap.mp m
    unfold accepted at credit
    split at credit
    · exact legal_credit (u:=u) (h u mem) x credit
    · contradiction
  · obtain ⟨z,held⟩ := weight_one one
    obtain ⟨budget,required⟩ := controlled (out:=debits us) held us h
    by_cases pos : 0 < weight (credits old us)
    · have paid := required pos
      have room := guard_le old z
      refine .inr ⟨weight_one (Nat.le_trans budget (Nat.le_trans paid (Nat.le_trans room one))),
        .inr ⟨z,?_,?_⟩⟩
      · exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le pos budget) paid
      · exact Nat.lt_of_lt_of_le pos budget
    · exact .inl (weight_zero (Nat.eq_zero_of_not_pos pos))

theorem flat_member {lib s env name src t body out x}
    (run : eval lib s env (flat name src t body) = .ok out) (m : Has x out) :
    ∃ rows item prev vs, eval lib s env src = .ok rows ∧ Has item rows ∧
      eval lib s ((name,item)::("累计." ++ name,prev)::env) body = .ok vs ∧ Has x vs := by
  obtain ⟨a,xs,ys,source,rfl,_,right⟩ := flat_trace run
  obtain ⟨_,_,_,h,mem⟩ := m
  cases h
  obtain ⟨item,inside,vs,⟨prev,k,u,e⟩,seen⟩ := right x mem
  exact ⟨_,item,prev,_,source,⟨_,_,_,rfl,inside⟩,e,_,_,_,rfl,seen⟩

theorem cat {P : V → Prop} {lib s env e g out}
    (run : eval lib s env (e.cat g) = .ok out)
    (left : ∀ v, eval lib s env e = .ok v → ∀ x, Has x v → P x)
    (right : ∀ v, eval lib s env g = .ok v → ∀ x, Has x v → P x) :
    ∀ x, Has x out → P x := by
  intro x m
  rcases Agree.from_cat run m with ⟨_,e,h⟩|⟨_,e,h⟩
  · exact left _ e _ h
  · exact right _ e _ h

theorem void {lib s env t out x}
    (run : eval lib s env (.empty .seq t) = .ok out) (h : Has x out) : False := by
  rw [E.empty,eval.eq_1] at run
  cases run
  obtain ⟨_,_,_,eq,m⟩ := h
  cases eq
  contradiction

theorem entry {lib s env x r old} {e tags data : E}
    (run : eval lib s env (e.pair (tags.pair data)) = .ok x)
    (ok : ∀ u, eval lib s env data = .ok u → Payload r old u) : Item r old x := by
  obtain ⟨_,_,_,rest,rfl⟩ := Agree.pair_run run
  obtain ⟨_,_,_,payload,rfl⟩ := Agree.pair_run rest
  rintro a b c eq
  cases eq
  exact ok _ payload

theorem charges {lib s env x r old} {plus minus extra : E}
    (run : eval lib s env (plus.pair (minus.pair extra)) = .ok x)
    (ok : ∀ p m, eval lib s env plus = .ok p → eval lib s env minus = .ok m → Issue r old p m) :
    Payload r old x := by
  obtain ⟨_,_,w,rest,rfl⟩ := Agree.pair_run run
  obtain ⟨_,_,d,_,rfl⟩ := Agree.pair_run rest
  rintro a b c eq
  cases eq
  exact ok _ _ w d

theorem plain_item {lib s env x r old} {head tags plus rest : E}
    (run : eval lib s env (head.pair (tags.pair (plus.pair rest))) = .ok x)
    (ok : ∀ p, eval lib s env plus = .ok p → Certified r p) : Item r old x := by
  apply entry run
  intro u e
  obtain ⟨_,_,credit,_,rfl⟩ := Agree.pair_run e
  intro p m tail eq
  cases eq
  exact .inl (ok _ credit)

theorem blank {lib s env x r old} {head tags rest : E}
    (run : eval lib s env (head.pair (tags.pair (Stock.noCounts.pair rest))) = .ok x) :
    Item r old x := by
  apply plain_item run
  intro p e
  rw [Stock.noCounts,E.empty,eval.eq_1] at e
  cases e
  exact empty_lines

end Rule.Ledger.Power
