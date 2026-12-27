import Finite.StockValue

namespace Rule.Ledger
open Casting Deal Death Space.Safety
set_option maxRecDepth 10000
set_option maxHeartbeats 700000

theorem projected (xs : List Count) :
    (xs.map Prod.fst).map code = xs.flatMap (fun x => [code x.1]) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,List.flatMap_cons,ih,List.cons_append,List.nil_append]

def entered := fieldsOf "涉及格" ((f "tokens").cat (f "adds")) Stock.countKeyT

theorem raw_keys {s b} (seen : Reads s b) (lib : Library) (env : Row) :
    eval lib s env entered = .ok (.many .seq Stock.countKeyT (b.affected.map code)) := by
  have combined : eval lib s env ((f "tokens").cat (f "adds")) =
      .ok (.many .seq countT ((b.old ++ b.plus).map row)) := by
    rw [List.map_append]
    exact eval_at_bin .append (Deal.Evidence.field_now seen.old) (Deal.Evidence.field_now seen.plus)
  rw [entered,fieldsOf,collect,Pool.affected,projected]
  apply Deal.Evidence.flat_rows combined
  intro x _ prev
  refine ⟨Stock.countKeyT,?_⟩
  simp only [E.one,E.first,v,eval.eq_4,eval.eq_2]
  rfl

structure Support (b : Pool) (xs : List Cell) : Prop where
  unique : xs.Nodup
  same : ∀ q, q ∈ xs ↔ q ∈ b.affected

theorem decode_keys {xs : List V} (good : ∀ x ∈ xs, ∃ c, x = code c) :
    ∃ ys : List Cell, xs = ys.map code := by
  induction xs with
  | nil => exact ⟨[],rfl⟩
  | cons x xs ih =>
    obtain ⟨q,rfl⟩ := good x (List.mem_cons_self ..)
    obtain ⟨ys,rfl⟩ := ih (fun y h => good y (List.mem_cons_of_mem _ h))
    exact ⟨q::ys,rfl⟩

theorem mem_codes {q : Cell} {xs : List Cell} : code q ∈ xs.map code ↔ q ∈ xs := by
  simp only [List.mem_map,encoded]
  simp

theorem distinct_keys (b : Pool) (cmp : V → V → Bool) :
    ∃ xs, Support b xs ∧ arrange .set cmp (b.affected.map code) = xs.map code := by
  let ys := arrange .set cmp (b.affected.map code)
  have mem (v : V) : v ∈ ys ↔ v ∈ b.affected.map code := by simp [ys,arrange]
  have valid (v : V) (m : v ∈ ys) : ∃ q, v = code q := by
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp ((mem v).mp m)
    exact ⟨q,rfl⟩
  obtain ⟨xs,h⟩ := decode_keys valid
  refine ⟨xs,⟨?_,?_⟩,h⟩
  · have single : ys.Nodup := Space.nodup_uniq _
    rw [h,List.Nodup,List.pairwise_map] at single
    exact single.imp (fun ne eq => ne (congrArg code eq))
  · intro q
    rw [← mem_codes,← h,mem,mem_codes]

theorem support_exact {s b} (seen : Reads s b) (lib : Library) (env : Row) :
    ∃ xs, Support b xs ∧ eval lib s env (unique entered) =
      .ok (.many .seq Stock.countKeyT (xs.map code)) := by
  obtain ⟨xs,ok,eq⟩ := distinct_keys b (fun a b =>
    decide ((Lean.toJson a).compress ≤ (Lean.toJson b).compress))
  refine ⟨xs,ok,?_⟩
  rw [← eq,unique,eval.eq_4,eval.eq_4,raw_keys seen]
  rfl

theorem balance_exact {s b} (seen : Reads s b) (lib : Library) (env : Row) :
    ∃ xs, Support b xs ∧ eval lib s env Stock.balances = .ok (cells (b.post xs)) := by
  obtain ⟨xs,keys,eq⟩ := support_exact seen lib env
  refine ⟨xs,keys,?_⟩
  change eval lib s env (flat "格" (unique entered) countT checkedRow) = _
  rw [cells,Pool.post,List.map_flatMap]
  apply Deal.Evidence.flat_rows eq
  intro q _ prev
  exact ⟨countT,row_exact seen lib _ q⟩

theorem support_perm {a b : Pool} {xs ys} (old : a.old.Perm b.old) (plus : a.plus.Perm b.plus)
    (left : Support a xs) (right : Support b ys) : xs.Perm ys := by
  have p : a.affected.Perm b.affected := (old.append plus).map _
  apply List.perm_iff_count.mpr
  intro q
  rw [set_count' _ left.unique,set_count' _ right.unique]
  simp only [left.same,right.same,p.mem_iff]

theorem balance_perm {s t a b lib lib' env env' vx vy}
    (before : Reads s a) (after : Reads t b)
    (old : a.old.Perm b.old) (minus : a.minus.Perm b.minus) (plus : a.plus.Perm b.plus)
    (x : eval lib s env Stock.balances = .ok (.many .seq countT vx))
    (y : eval lib' t env' Stock.balances = .ok (.many .seq countT vy)) :
    vx.Perm vy := by
  obtain ⟨xs,l,e⟩ := balance_exact before lib env
  obtain ⟨ys,r,f⟩ := balance_exact after lib' env'
  rw [e] at x;rw [f] at y
  cases x;cases y
  have same : a.atCell = b.atCell := by
    funext q
    simp only [Pool.atCell,visible_perm old minus plus]
  unfold Pool.post
  rw [same]
  exact ((support_perm old plus l r).flatMap_right _).map _

end Rule.Ledger
