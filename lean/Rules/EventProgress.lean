import Space.SafetyCases
import Rules.Event
import Finite.DeathPlot

/-! 联合参数的决定者来自实际表的第一行。只要有决定者，就不可能没有
    参数行。对表的生成方式、行数、席数都没有假设。 -/
namespace Rule.Joint
open Casting Deal Death Space.Safety Space.Cost

private theorem nonempty_fold (lib : Library) (s : Snapshot) (env : Row)
    (name : String) (ne : name ≠ "累计." ++ name) (term : E) (t result : Ty)
    (xs pre : List V) (x : V) :
    (x::xs).foldlM (fun r a => eval lib s ((name,a)::("累计." ++ name,r)::env)
        ((acc name).cat (.one .seq term))) (.many .seq t pre) ≠ .ok (.many .seq result []) := by
  intro eq
  induction xs generalizing x pre with
  | nil | cons y ys ih =>
    rw [List.foldlM_cons] at eq
    have get : eval lib s ((name,x)::("累计." ++ name,.many .seq t pre)::env)
        (acc name) = .ok (.many .seq t pre) := by
      have d : ("累计." ++ name == name) = false := by simp [Ne.symm ne]
      simp [acc,v,eval,List.lookup,d,need]
    rw [E.cat,eval.eq_5,get] at eq
    obtain ⟨_,q,rest⟩ := ok_bind eq
    obtain ⟨_,a,q⟩ := ok_bind q
    cases a
    obtain ⟨_,b,q⟩ := ok_bind q
    rw [E.one,eval.eq_4] at b
    obtain ⟨value,_,b⟩ := ok_bind b
    cases b
    cases q
    first
    | change Except.ok (V.many .seq t (pre ++ [value])) = _ at rest
      simp at rest
    | exact ih (pre ++ [value]) y rest

theorem collect_empty {lib s env name src t term result}
    (ne : name ≠ "累计." ++ name)
    (eq : eval lib s env (collect name src t term) = .ok (.many .seq result [])) :
    ∃ u, eval lib s env src = .ok (.many .seq u []) := by
  rw [collect,flat,eval.eq_8] at eq
  obtain ⟨_,cells,q⟩ := ok_bind eq
  split at q <;> try contradiction
  rename_i u xs
  rw [E.empty,eval.eq_1] at q
  cases xs with
  | nil => exact ⟨_,cells⟩
  | cons x xs => exact False.elim (nonempty_fold _ _ _ _ ne _ _ _ xs [] x q)

private theorem closed_call (lib : Library) (s : Snapshot) (env : Row) (k : String) :
    eval lib s env (expr k) = eval lib s [] (expr k) := by
  unfold expr E.b
  rw [eval.eq_9,eval.eq_9,eval.eq_1,eval.eq_1]

private theorem fold_zero {lib s env xs name acc body init t}
    (eq : eval lib s env xs = .ok (.many .seq t [])) :
    eval lib s env (.fold name acc xs init body) = eval lib s env init := by
  rw [eval.eq_8,eq]
  cases eval lib s env init <;> rfl

private theorem no_first {lib s k tx} (t : Ty) (env : Row)
    (eq : eval lib s [] (expr k) = .ok (.many .seq tx [])) :
    eval lib s env (first t (expr k)) = .ok (.many .seq (part t) []) := by
  rw [first,Casting.get,eval.eq_5,nth,eval.eq_5,closed_call _ _ env,eq,
    E.n,eval.eq_1,E.empty,eval.eq_1]
  rfl

private def represented (t : Ty) (k : String) :=
  anyOf "权属" (first t (expr k)) ((v "权属").first.first.has (v "共同席"))
private def contribution (t : Ty) (k : String) :=
  (acc "共同席").cat (.cond (represented t k) (.one .seq (v "共同席")) (.empty .seq seatT))

private theorem nobody {lib s k tx} (t : Ty) (xs : List V)
    (eq : eval lib s [] (expr k) = .ok (.many .seq tx [])) :
    xs.foldlM (fun r a => eval lib s [("共同席",a),("累计.共同席",r)]
      (contribution t k)) (.many .seq seatT []) = .ok (.many .seq seatT []) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldlM_cons]
    have guard : eval lib s [("共同席",x),("累计.共同席",.many .seq seatT [])]
        (represented t k) = .ok (.b false) := by
      rw [represented,anyOf,fold_zero (no_first t _ eq),E.b,eval.eq_1]
      rfl
    have zero : eval lib s [("共同席",x),("累计.共同席",.many .seq seatT [])]
        (contribution t k) = .ok (.many .seq seatT []) := by
      rw [contribution,E.cat,eval.eq_5,eval_cond guard]
      simp only [acc,v,eval.eq_2,E.empty,eval.eq_1]
      rfl
    rw [zero]
    exact ih

theorem positive_menu {lib s t k label} (on : Positive lib s (audience t (expr k))) :
    Positive lib s (menu label (expr k)) := by
  intro output empty
  obtain ⟨tx,q⟩ := collect_empty (by decide : "整行" ≠ "累计." ++ "整行") empty
  apply on seatT
  change eval lib s [] (.fold "共同席" "累计.共同席" Deal.seats (.empty .seq seatT)
    (contribution t k)) = _
  rw [eval.eq_8,Deal.seats,eval.eq_1,E.empty,eval.eq_1]
  exact nobody t (["J","0","1","2"].map (V.key "席")) q

end Rule.Joint
