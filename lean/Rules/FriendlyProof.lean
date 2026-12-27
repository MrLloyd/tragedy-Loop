import Rules.Friendly
import Rules.DealSafetyRows
import Finite.Eval
import Finite.Visits

namespace Rule.Friendly.Evidence
open Casting Deal Round Stock
open Rule.Deal.Evidence
set_option maxRecDepth 4096

abbrev Pair := V × V
def encoded (x : Pair) := V.pair x.1 x.2

theorem project {lib s env items name t} {xs : List Pair}
    (ran : eval lib s env items = .ok (.many .seq t (xs.map encoded))) :
    eval lib s env (fieldsOf name items optionT) = .ok (.many .seq optionT (xs.map Prod.fst)) := by
  have hx : xs.map Prod.fst = xs.flatMap (fun x => [x.1]) := by
    clear ran
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [ih]
  rw [hx, fieldsOf, collect]
  apply flat_rows ran
  intro x _ vs
  refine ⟨x.1.ty,?_⟩
  simp [v,encoded,E.one,E.first,eval.eq_2,eval.eq_4,List.lookup_cons,
        need,Bind.bind,Except.bind,Unary.apply]

def bounds (lib : Library) (s : Snapshot) (env : Row) (q : E)
    (x : Pair) (vs : List V) :=
  eval lib s (("候选项",encoded x)::("累计.候选项",.many .seq choiceT vs)::env)
    (allowCandidate q.first (v "候选项").second)

theorem select_rows {lib s env q} {xs : List Pair} {p : Pair → Bool}
    (ran : eval lib s env (offeredRows q) = .ok (.many .seq choiceT (xs.map encoded)))
    (tests : ∀ x ∈ xs, ∀ vs, bounds lib s env q x vs = .ok (.b (p x))) :
    eval lib s env (effectiveMenu q) =
      .ok (.many .seq optionT ((xs.filter p).map Prod.fst)) := by
  unfold effectiveMenu
  apply project (t := choiceT)
  have hx : (xs.filter p).map encoded = xs.flatMap (fun x => if p x then [encoded x] else []) := by
    clear ran tests
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      cases h : p x <;> simp [h,ih]
  rw [hx, keep]
  apply flat_rows ran
  intro x hx vs
  have ht := tests x hx vs
  unfold bounds v at ht
  cases h : p x
  · refine ⟨choiceT,?_⟩
    simp [eval.eq_6,ht,h,E.empty,v,eval.eq_1,Bind.bind,Except.bind,Pure.pure,Except.pure]
  · refine ⟨(encoded x).ty,?_⟩
    simp [eval.eq_6,ht,h,E.one,v,eval.eq_4,eval.eq_2,Bind.bind,Except.bind,Unary.apply,
      List.lookup_cons,need]

end Rule.Friendly.Evidence
