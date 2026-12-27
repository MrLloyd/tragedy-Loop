import Rules.EventRoster
import Rules.EventStockGraph
import Finite.StockTransferLaw

namespace Rule.Ledger
open Casting Deal Deal.Evidence Space.Cost Space.Safety Progress Machine Death
set_option maxRecDepth 12000
set_option maxHeartbeats 1100000

def independent (k : String) (e : E) :=
  SameBatch.avoids k e && SameBatch.avoids ("命中." ++ k) e

theorem unaffected {lib s env name e v}
    (free : independent name e) (read : eval lib s env e = .ok v) (x y) :
    eval lib s ((name,x)::("命中." ++ name,y)::env) e = .ok v := by
  obtain ⟨h,i⟩ := Bool.and_eq_true_iff.mp free
  exact (SameBatch.omission lib s _ x _ e h []).trans
    ((SameBatch.omission lib s _ y _ e i []).trans read)

def findBody (k : String) (e : E) :=
  E.cond ((v k).first.eq e) (v k).second (v ("命中." ++ k))

theorem lookup_fold {lib s env k e query}
    (free : independent k e) (needle : eval lib s env e = .ok query)
    (diff : ("命中." ++ k == k) = false)
    (xs : List (V × V)) (fallback : V) :
    (xs.map (fun a => V.pair a.1 a.2)).foldlM
      (fun r x => eval lib s ((k,x)::("命中." ++ k,r)::env) (findBody k e)) fallback =
    .ok (xs.foldl (fun r p => if p.1 = query then p.2 else r) fallback) := by
  induction xs generalizing fallback with
  | nil => rfl
  | cons x xs ih =>
    have hit : eval lib s ((k,.pair x.1 x.2)::("命中." ++ k,fallback)::env)
        ((v k).first.eq e) = .ok (.b (x.1 == query)) :=
      eval_at_bin .eq
        (show eval lib s ((k,.pair x.1 x.2)::("命中." ++ k,fallback)::env) (v k).first =
          .ok x.1 by simp [v,E.first,eval.eq_2,eval.eq_4,List.lookup_cons,need,
            Unary.apply,Bind.bind,Except.bind]) (unaffected free needle _ _)
    have out : eval lib s ((k,.pair x.1 x.2)::("命中." ++ k,fallback)::env)
        (findBody k e) = .ok (if x.1 = query then x.2 else fallback) := by
      rw [findBody,eval_cond hit]
      simp only [beq_iff_eq]
      split
      · simp [v,E.second,eval.eq_2,eval.eq_4,List.lookup_cons,need,Unary.apply,Bind.bind,Except.bind]
      · simp [v,eval.eq_2,List.lookup_cons,diff,need]
    rw [List.foldl_cons,List.map_cons,List.foldlM_cons,out]
    exact ih _

theorem embedded_values {lib s env kind names key e a}
    (free : independent key e) (needle : eval lib s env e = .ok (.key kind a))
    (diff : ("命中." ++ key == key) = false)
    (mem : a ∈ names) :
    eval lib s env (lookup key (embedding kind names) e (pos "无位置")) =
      .ok (.key "位置" a) := by
  let tag (q : String) := (V.key kind q,V.key "位置" q)
  let select := fun r (p : V × V) => if p.1 = V.key kind a then p.2 else r
  have retains (xs : List String) : (xs.map tag).foldl select (.key "位置" a) = .key "位置" a := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [List.map_cons,List.foldl_cons]
      have here : select (.key "位置" a) (tag x) = .key "位置" a := by simp [select,tag]
      rwa [here]
  have gets (xs : List String) (m : a ∈ xs) (r) :
      (xs.map tag).foldl select r = .key "位置" a := by
    induction xs generalizing r with
    | nil => contradiction
    | cons x xs ih =>
      rw [List.map_cons,List.foldl_cons]
      rcases List.mem_cons.mp m with rfl|rest
      · rw [show select r (tag a) = V.key "位置" a from if_pos rfl]
        exact retains xs
      · exact ih rest _
  have data : eval lib s env (embedding kind names) =
      .ok (.many .seq (.pair (.key kind) placeT)
        ((names.map tag).map (fun u => .pair u.1 u.2))) := by
    rw [embedding,eval.eq_1,List.map_map];rfl
  have initial : eval lib s env (pos "无位置") = .ok (.key "位置" "无位置") := by
    rw [pos,E.key,eval.eq_1];rfl
  rw [lookup,eval_at_fold data initial]
  exact (lookup_fold free needle diff (names.map tag) _).trans (congrArg Except.ok (gets names mem _))

theorem card_value {lib s env e a}
    (free : independent "卡注入" e) (needle : eval lib s env e = .ok (.key "卡" a))
    (mem : a ∈ characterNames) :
    eval lib s env (fromCard e) = .ok (.key "位置" a) :=
  embedded_values free needle (by decide) mem

theorem area_value {lib s env e a}
    (free : independent "区注入" e) (needle : eval lib s env e = .ok (.key "区域" a))
    (mem : a ∈ boardNames) :
    eval lib s env (fromArea e) = .ok (.key "位置" a) :=
  embedded_values free needle (by decide) (List.mem_append_left _ mem)

theorem area_member {a} : V.key "区域" a ∈ boardNames.map (V.key "区域") ↔ a ∈ boardNames := by
  simp

theorem site_member {r a} (h : V.key "卡" a ∈ Invariant.entities r) :
    V.key "位置" a ∈ Invariant.entityPlaces r :=
  List.mem_filterMap.mpr ⟨_,h,rfl⟩

end Rule.Ledger
