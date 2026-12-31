import Protagonist.ModuleDealt

/-! 正式的点筹按末项查找。每个索引至多一次，故与公开表的重数相等。
    种类只计算正数格，通过正式六种筹码的双向包含核对。 -/
namespace Joint.ModuleSupport.Real
open Rule Rule.Machine Rule.Deal Rule.Deal.Evidence Rule.Space Rule.Space.Cost
  Rule.Space.Safety Rule.Progress SlotRelation CastStage
open Rule.Casting hiding card
set_option maxRecDepth 18500
set_option maxHeartbeats 1700000

variable {s : Seed} {g : Input} {d : Digits} {cap i : Nat} {a b : String}
  {q : Query} {root t : State} {snap : Snapshot}

open Rule.Death Delta
variable {p : Panel} {r : Row} {lib : Library} {env : Row}

theorem measure_of_mem {vals : List Ledger.Count} {c : Ledger.Cell} {n : Nat}
    (single : (vals.map Prod.fst).Nodup) (mem : (c,n) ∈ vals) :
    Ledger.measure c vals = n := by
  induction vals with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp single
    rw [Ledger.head_measure]
    rcases List.mem_cons.mp mem with rfl|rest
    · rw [Ledger.absent fresh];simp
    have neq : x.1 ≠ c := fun e => fresh (e.symm ▸ List.mem_map_of_mem (f := Prod.fst) rest)
    rw [if_neg neq,ih nd rest,Nat.zero_add]

def amounts (vals : List Ledger.Count) :=
  vals.map fun x => (Ledger.code x.1,V.n x.2)

theorem funds (h : Ledger.Ready r) (matchTokens : snap.now.lookup "tokens" = r.lookup "tokens")
    (sync : Supplies r p) {x k : E} {kind : String} (valid : a ∈ characterNames)
    (free : Ledger.independent "点筹" ((fromCard x).pair k))
    (inside : Ledger.independent "卡注入" x) (arg : eval lib snap env x = .ok (.key "卡" a))
    (tok : eval lib snap env k = .ok (.key "种类" kind)) :
    eval lib snap env (rawCount x k) = .ok (.n (p.count a kind)) := by
  obtain ⟨vals,lk,good⟩ := h
  have data : eval lib snap env (f "tokens") = .ok (.many .seq countT ((amounts vals).map encodeRow)) := by
    rw [amounts,List.map_map]
    exact field_now (matchTokens.trans lk)
  have needle : eval lib snap env ((fromCard x).pair k) = .ok (Ledger.code (a,kind)) :=
    eval_at_bin .pair (Ledger.card_value inside arg valid) tok
  rw [sync.count _ _ _ lk]
  have zero : eval lib snap env (.n 0) = .ok (.n 0) := by rw [E.n,eval.eq_1];rfl
  apply lookup_selected data zero free needle (by decide)
  · by_cases occurs : (a,kind) ∈ vals.map Prod.fst
    · obtain ⟨⟨b,n⟩,mem,eq⟩ := List.mem_map.mp occurs
      change b = _ at eq
      subst b
      rw [measure_of_mem good.single mem]
      exact .inl (List.mem_map.mpr ⟨_,mem,rfl⟩)
    · exact .inr (by rw [Ledger.absent occurs])
  · intro value found
    obtain ⟨⟨b,n⟩,mem,eq⟩ := List.mem_map.mp found
    have same : b = (a,kind) := Ledger.encoded.mp (Prod.mk.inj eq).1
    subst b
    rw [measure_of_mem good.single mem]
    exact (Prod.mk.inj eq).2.symm

private theorem count_once {α : Type} [DecidableEq α] (x : α) {xs : List α}
    (nd : xs.Nodup) : xs.count x = if x ∈ xs then 1 else 0 := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.nodup_cons] at nd
    by_cases e : a = x
    · subst a
      simp [List.count_cons,List.count_eq_zero_of_not_mem nd.1]
    · simp [List.count_cons,e,Ne.symm e,ih nd.2]

theorem same_len {α : Type} [DecidableEq α] {xs ys : List α}
    (nx : xs.Nodup) (ny : ys.Nodup) (same : ∀ x, x ∈ xs ↔ x ∈ ys) :
    xs.length = ys.length := by
  apply List.Perm.length_eq
  exact List.perm_iff_count.mpr fun x => by rw [count_once x nx,count_once x ny];simp [same]

theorem number_varieties (h : Ledger.Ready r) (sync : Supplies r p) (a : String) :
    p.variety a = (Ledger.kinds.filter (fun k => decide (0 < p.count a k))).length := by
  let xs := p.counters.map Prod.fst
  let ys := Ledger.kinds.filter (fun k => decide (0 < p.count a k))
  have nd : (Ledger.kinds.map (Prod.mk a)).Nodup := by
    simp [Ledger.kinds,List.nodup_cons]
  have eq : (xs.filter (·.1 == a)).length = (ys.map (Prod.mk a)).length := by
    apply same_len (List.Pairwise.filter _ sync.positive.1.single)
      (((List.filter_sublist (l := Ledger.kinds) (p := fun k => decide (0 < p.count a k))).map
        (Prod.mk a)).nodup nd)
    rintro ⟨b,k⟩
    simp only [xs,ys,List.mem_filter,List.mem_map,Prod.mk.injEq,beq_iff_eq,decide_eq_true_eq]
    obtain ⟨vals,read,good⟩ := h
    constructor
    · rintro ⟨⟨⟨c,n⟩,mem,eq'⟩,beq⟩
      subst b
      change c = _ at eq'
      subst c
      obtain ⟨pos,amount⟩ := (sync.at_token _ _ _ read).mp mem
      have occurs : (a,k) ∈ vals.map Prod.fst := by
        apply Classical.byContradiction
        intro absent
        rw [Ledger.absent absent] at amount
        omega
      obtain ⟨⟨key,_⟩,m,eq⟩ := List.mem_map.mp occurs
      change key = _ at eq
      subst key
      exact ⟨k,⟨(good.domain _ m).1,by rw [sync.count _ _ _ read,amount];exact pos⟩,rfl,rfl⟩
    · rintro ⟨u,⟨_,pos⟩,e1,e2⟩
      subst b u
      rw [sync.count _ _ _ read] at pos
      exact ⟨⟨_,(sync.at_token a k _ read).mpr ⟨pos,rfl⟩,rfl⟩,rfl⟩
  simpa [Panel.variety,List.countP_eq_length_filter,xs,ys,List.filter_map,Function.comp_def] using eq

end Joint.ModuleSupport.Real
