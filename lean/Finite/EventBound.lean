import Finite.EventInvariant
import Space.CostEdges

/-! 任意初始实参和任意成功的求值结果都受段列容量约束。 -/
namespace Rule.Event.Bound
open Casting Death Space.Cost

set_option maxRecDepth 4096
set_option maxHeartbeats 900000

def Fits (n : Nat) (v : V) := ∃ xs, v = planV xs ∧ cost xs ≤ n ∧ LegalPlan xs
def Within (n : Nat) (v : V) :=
  ∃ ys, v = .many .seq planT ys ∧ ∀ y ∈ ys, Fits n y

theorem Fits.zero (x : V) (fit : Fits 0 x) : x = planV [] := by
  obtain ⟨xs,rfl,limit,_⟩ := fit
  cases xs with
  | nil => rfl
  | cons a as =>
    have : 1 ≤ credit a := by unfold credit; split <;> omega
    simp only [cost,List.map_cons,List.sum_cons] at limit
    omega

theorem Fits.empty (n : Nat) : Fits n (planV []) := ⟨[],rfl,Nat.zero_le _,by simp [LegalPlan]⟩

theorem Fits.mono {v n m} (h : Fits n v) (le : n ≤ m) : Fits m v := by
  obtain ⟨xs,rfl,b,v⟩ := h
  exact ⟨xs,rfl,Nat.le_trans b le,v⟩

private def rawLink (xs : Schedule) (tag : V) :=
  (calls.map callRow).contains (.pair (codeV (firstKey xs)) tag)

private theorem invoke (lib : Library) (s : Snapshot) (xs : Schedule) (tag : V) :
    eval lib s [("轨",.pair (planV xs) tag)] invocation = .ok (.b (rawLink xs tag)) := by
  cases xs <;>
    simp only [invocation,E.has,E.pair,E.first,E.second,E.n,missing,event,E.key,head,Casting.get,
      nth,v,eval] <;> rfl

theorem advance {lib ds : Library} (s : Snapshot) (xs : Schedule) (tag : V) (legal : LegalPlan xs)
    (address : locate plans.key lib = some (plans,ds)) :
    ∃ ys, eval lib s [("轨",.pair (planV xs) tag)] advanceOne.body = .ok (planV ys) ∧
      cost ys ≤ cost xs - 1 ∧ LegalPlan ys := by
  cases yes : rawLink xs tag with
  | true =>
    obtain ⟨r,_,eq⟩ := List.mem_map.mp (List.contains_iff_mem.mp yes)
    have h : tag = routeV (some r.2) := (V.pair.inj eq).2.symm
    subst tag
    exact ⟨_,advance_exact s xs (some r.2) address,decreases advance_relation,
      valid_next legal (some r.2)⟩
  | false =>
    refine ⟨xs.tail,?_,decreases ?_,fun x hx => legal x (List.mem_of_mem_tail hx)⟩
    · let env := [("轨",V.pair (planV xs) tag)]
      let extra := E.cond invocation (plan (Casting.get (v "轨").second missing)) noPlan
      have hx : eval lib s env extra = .ok (planV []) := by
        unfold extra
        rw [eval_cond (invoke _ _ _ _),yes]
        change eval lib s _ noPlan = _
        rw [noPlan,E.empty,eval.eq_1]; rfl
      change eval lib s env (E.bin .append extra _) = _
      exact (eval_at_bin .append hx (pending_raw lib s xs tag)).trans rfl
    · cases xs with
      | nil => exact .idle
      | cons k as => exact .next k as

theorem call_result {lib ds s env x d y}
    (address : locate (Formula.key d) lib = some (d,ds))
    (success : eval lib s env (.call d.key x) = .ok y) :
    ∃ v, eval lib s env x = .ok v ∧ eval ds s [(d.arg,v)] d.body = .ok y := by
  rw [eval.eq_9] at success
  obtain ⟨v,cell,_⟩ := ok_bind success
  rw [← eval.eq_9,eval_at_call cell address] at success
  exact ⟨v,cell,success⟩

theorem cond_result {lib s env test x y z}
    (success : eval lib s env (.cond test x y) = .ok z) :
    eval lib s env x = .ok z ∨ eval lib s env y = .ok z := by
  rw [eval.eq_6] at success
  obtain ⟨v,h,r⟩ := ok_bind success
  cases v <;> try contradiction
  rename_i b
  cases b
  · exact .inr r
  · exact .inl r

def Cell (lib : Library) (s : Snapshot) (env : Row) (name : String) (t : Ty)
    (term : E) (x : V) (pre : List V) (y : V) : Prop :=
  eval lib s ((name,x)::("累计." ++ name,.many .seq t pre)::env) term = .ok y

theorem folding {lib s env name t term out}
    (ne : name ≠ "累计." ++ name) (P : V → Prop) (xs pre : List V)
    (base : ∀ x ∈ pre, P x)
    (each : ∀ x ∈ xs, ∀ ps y, Cell lib s env name t term x ps y →
      ∃ ys u, y = .many .seq u ys ∧ ∀ a ∈ ys, P a)
    (ok : xs.foldlM (fun r x => eval lib s ((name,x)::("累计." ++ name,r)::env)
      ((acc name).cat term)) (.many .seq t pre) = .ok out) :
    ∃ ys, out = .many .seq t ys ∧ ∀ y ∈ ys, P y := by
  induction xs generalizing pre with
  | nil => cases ok; exact ⟨_,rfl,base⟩
  | cons x xs ih =>
    rw [List.foldlM_cons] at ok
    obtain ⟨_,first,rest⟩ := ok_bind ok
    have get : eval lib s ((name,x)::("累计." ++ name,.many .seq t pre)::env)
        (acc name) = .ok (.many .seq t pre) := by
      have d : ("累计." ++ name == name) = false := by simp [Ne.symm ne]
      simp [acc,v,eval,List.lookup,d,need]
    rw [E.cat,eval.eq_5,get] at first
    obtain ⟨_,a,first⟩ := ok_bind first
    cases a
    obtain ⟨y,b,first⟩ := ok_bind first
    obtain ⟨ys,u,rfl,hy⟩ := each _ (by simp) _ _ b
    cases first
    apply ih (pre ++ ys) _ (fun z hz => each z (List.mem_cons_of_mem _ hz)) rest
    intro z hz
    exact (List.mem_append.mp hz).elim (base z) (hy z)

theorem collected {lib s env name t term src out u xs}
    (ne : name ≠ "累计." ++ name) (P : V → Prop)
    (source : eval lib s env src = .ok (.many .seq u xs))
    (each : ∀ x ∈ xs, ∀ ps y, Cell lib s env name t term x ps y → P y)
    (ok : eval lib s env (collect name src t term) = .ok out) :
    ∃ ys, out = .many .seq t ys ∧ ∀ y ∈ ys, P y := by
  have init : eval lib s env (.empty .seq t) = .ok (.many .seq t []) := by rw [E.empty,eval];rfl
  rw [collect,flat,eval_at_fold source init] at ok
  apply folding ne P xs [] (by simp) _ ok
  intro x hx pre v h
  rw [Cell,E.one,eval.eq_4] at h
  obtain ⟨y,b,h⟩ := ok_bind h
  cases h
  exact ⟨[y],_,rfl,by simpa using each x hx pre y b⟩

end Rule.Event.Bound
