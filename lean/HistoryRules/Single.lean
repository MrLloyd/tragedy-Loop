import HistoryRules.Route
import HistoryRules.Memo

/-! D。绝不因建议器只返回一个值而假设域为单例，单独查正式前两项。 -/
namespace HistoryRules
open Lean Rule Rule.Machine Inverse Inverse.Incremental

def shared : Stepper Memo := ⟨emptyMemo,memoStep,memoStep_eq⟩

private theorem only_label {n : Normal} {l : Label} (eq : n.page 0 2 = [l]) :
    n.labels = [l] := by
  rw [page_exact,List.drop_zero] at eq
  generalize n.labels = ls at *
  cases ls with
  | nil => contradiction
  | cons x xs => cases xs <;> simp_all

/-- 在常见的多值菜单上免做额外的探测，此条件没有排除作用。 -/
private def worthChecking (s : State) : Bool :=
  match s.pc with
  | .live (.run f) _ => !["首队长","后手放置","放置0","放置1","放置2","五任意","六友好",
        "九任意","整组推理","答题","字母","手下初区"].contains f.address
  | _ => false

def uniqueNext (s : State) (mem : Memo) : Option (State × Memo × Nat) :=
  if worthChecking s then
    match normalize Round.program s with
    | .ok (some n) =>
      match n.page 0 2 with
      | [l] =>
        let result := memoDispatch s n l mem
        result.1.toOption.map (fun u => (u,result.2))
      | _ => none
    | _ => none
  else none

theorem uniqueNext_eq {s : State} {mem : Memo} {u : State} {z : Memo × Nat}
    (ok : uniqueNext s mem = some (u,z)) : children Round.program s = [u] := by
  unfold uniqueNext at ok
  split at ok
  · split at ok
    next n hn =>
      split at ok
      next l hl =>
        obtain ⟨v,hv,ev⟩ := Option.map_eq_some'.mp ok
        rw [memoDispatch_eq,dispatch,if_pos ((accepts_iff ..).mpr
          (show l ∈ n.labels by rw [only_label hl]; simp))] at hv
        have uv := (Prod.mk.inj ev).1
        rw [children,hn]
        simp only [only_label hl,List.filterMap_cons,hv,List.filterMap_nil,uv]
      next => contradiction
    next => contradiction
  · contradiction

variable {a : Audience}

/-- 单分支的前沿按原始分割保存，其余入口沿用有证的试探和原域后备搜索。 -/
def follow (h : String) (x : Incremental.Node a) (m : Memo) :
    Nat → Reply a × Memo × Nat
  | 0 => (keep x 0 (base x.view h),m,0)
  | b+1 =>
    if (base x.view h).hit || (base x.view h).error.isSome then route plan shared h x (b+1) m
    else match uniqueNext x.state m with
      | none => route plan shared h x (b+1) m
      | some (u,mem,n) =>
        let z := follow h (node a x.w u) mem b
        (combine plan h x [z.1],z.2.1,n + z.2.2)

theorem follow_ok (h : String) (x : Incremental.Node a) (m : Memo) (b : Nat) :
    Correct h x b (follow h x m b).1 := by
  induction b generalizing x m with
  | zero => rw [follow]; exact keep_ok _ _ (base_zero x h)
  | succ b ih =>
    rw [follow]
    split
    · exact route_ok ..
    · split
      · exact route_ok ..
      next u mem n he =>
        have same := uniqueNext_eq he
        have result := combine_ok (h := h) (b := b) plan x
          (fun v => (follow h (node a x.w v) mem b).1) (fun v => ih _ _)
        rw [same] at result
        exact result

def singleWorker : Worker Memo :=
  ⟨emptyMemo,fun h x b m => follow h x m b,fun h x b m => follow_ok h x m b⟩

end HistoryRules
