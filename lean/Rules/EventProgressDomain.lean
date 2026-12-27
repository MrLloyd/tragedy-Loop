import Rules.EventProgress
import Finite.BatchIndependent

namespace Rule.Event.Evidence
open Casting Deal Space.Safety Space.Cost

theorem positive_collect {lib s name src t term}
    (ne : name ≠ "累计." ++ name) (some : Positive lib s src) :
    Positive lib s (collect name src t term) := by
  intro _ e
  obtain ⟨u,h⟩ := Joint.collect_empty ne e
  exact some u h

theorem positive_origins {lib s a} : Positive lib s (Dusk.origins a) := by
  intro t h
  unfold Dusk.origins unique at h
  rw [eval.eq_4] at h
  obtain ⟨_,q,h⟩ := ok_bind h
  rw [eval.eq_4] at q
  obtain ⟨v,r,q⟩ := ok_bind q
  rw [E.cat,eval.eq_5] at r
  obtain ⟨_,one,r⟩ := ok_bind r
  obtain ⟨b,arg,r⟩ := ok_bind r
  rw [E.one,eval.eq_4] at one
  obtain ⟨x,_,one⟩ := ok_bind one
  cases one
  cases b <;> try contradiction
  case many k u xs =>
    cases r
    cases q
    simp only [Unary.apply,V.pack,arrange,List.singleton_append,Except.ok.injEq,
      V.many.injEq] at h
    have keep : x ∈ (x::xs) := List.mem_cons_self ..
    have ne := List.ne_nil_of_mem ((Space.mem_uniq ..).mpr
      ((List.mergeSort_perm (x::xs) (fun a b => decide ((Lean.toJson a).compress ≤
        (Lean.toJson b).compress))).mem_iff.mpr keep))
    exact ne h.2.2

private def chosen (name : String) (t : Ty) (p : E) :=
  (acc name).cat (.cond p (.one .seq (v name)) (.empty .seq t))

private theorem no_kept {lib s env name t p u}
    (ne : name ≠ "累计." ++ name) (xs pre : List V)
    (h : xs.foldlM (fun r a => eval lib s ((name,a)::("累计." ++ name,r)::env)
        (chosen name t p)) (.many .seq t pre) = .ok (.many .seq u [])) :
    pre = [] ∧ ∀ a ∈ xs, eval lib s ((name,a)::("累计." ++ name,.many .seq t [])::env) p =
      .ok (.b false) := by
  induction xs generalizing pre with
  | nil => cases h; simp
  | cons a xs ih =>
    rw [List.foldlM_cons] at h
    obtain ⟨_,one,h⟩ := ok_bind h
    have old : eval lib s ((name,a)::("累计." ++ name,.many .seq t pre)::env)
        (acc name) = .ok (.many .seq t pre) := by
      have d : ("累计." ++ name == name) = false := by simp [Ne.symm ne]
      simp [acc,v,eval,List.lookup,d,need]
    rw [chosen,E.cat,eval.eq_5,old] at one
    obtain ⟨_,eq,one⟩ := ok_bind one
    cases eq
    obtain ⟨_,part,one⟩ := ok_bind one
    rw [eval.eq_6] at part
    obtain ⟨x,answer,part⟩ := ok_bind part
    cases x <;> try contradiction
    case b flag =>
      cases flag with
      | true =>
        simp only [if_true,E.one,eval.eq_4,v,eval.eq_2,List.lookup_cons,beq_self_eq_true,
          need,Bind.bind,Except.bind,Unary.apply,Except.ok.injEq] at part
        cases part
        cases one
        have := (ih (pre ++ [a]) h).1
        simp at this
      | false =>
        simp only [Bool.false_eq_true,if_false,E.empty,eval.eq_1] at part
        cases part
        cases one
        obtain ⟨eq,tail⟩ := ih (pre ++ []) h
        simp only [List.append_nil] at eq
        subst pre
        exact ⟨rfl,fun b hb => (List.mem_cons.mp hb).elim
          (fun e => e.symm ▸ answer) (tail _)⟩

private theorem not_different {lib s a z env}
    (h : eval lib s (("目的区",a)::env) (neg (v "目的区") z) = .ok (.b false)) :
    eval lib s (("目的区",a)::env) z = .ok a := by
  rw [neg,no,eval.eq_4] at h
  obtain ⟨v,q,h⟩ := ok_bind h
  rw [E.eq,eval.eq_5] at q
  obtain ⟨x,e,q⟩ := ok_bind q
  obtain ⟨y,r,q⟩ := ok_bind q
  simp [Casting.v,eval.eq_2,need] at e
  cases e
  cases q
  simp [Unary.apply,Binary.apply] at h
  exact r.trans (congrArg Except.ok h.symm)

theorem positive_destinations {lib s z}
    (one : SameBatch.avoids "目的区" z) (two : SameBatch.avoids "累计.目的区" z) :
    Positive lib s (destinations z) := by
  intro u h
  rw [destinations,keep,flat,eval.eq_8,boards,eval.eq_1,E.empty,eval.eq_1] at h
  let zones := ["医院","神社","都市","学校"].map (V.key "区域")
  have all := (no_kept (lib := lib) (s := s) (env := []) (t := areaT)
    (p := neg (v "目的区") z) (u := u)
    (by decide : "目的区" ≠ "累计." ++ "目的区") zones [] h).2
  have constant : ∀ x ∈ zones, eval lib s [] z = .ok x := by
    intro x hx
    have eq := not_different (all x hx)
    change eval lib s [("目的区",x),("累计.目的区",.many .seq areaT [])] z = .ok x at eq
    rw [show eval lib s [("目的区",x),("累计.目的区",.many .seq areaT [])] z =
        eval lib s [("累计.目的区",.many .seq areaT [])] z from
      SameBatch.omission _ _ _ _ _ _ one [],show eval lib s [("累计.目的区",.many .seq areaT [])] z =
        eval lib s [] z from SameBatch.omission _ _ _ _ _ _ two []] at eq
    exact eq
  have hospital := constant (.key "区域" "医院") (by simp [zones])
  have shrine := constant (.key "区域" "神社") (by simp [zones])
  rw [hospital] at shrine
  exact (by decide : "医院" ≠ "神社") (V.key.inj (Except.ok.inj shrine)).2

theorem isolation_usable {p s n} (shape : n.offer = isolationOffer) : Usable p s n :=
  usable_words shape positive_one (positive_destinations (by decide) (by decide))

theorem menu_usable {p s n k title t}
    (shape : n.offer = .select (Joint.audience t (expr k)) (Joint.menu title (expr k)))
    (on : Space.Safety.yes (eval p.library (restrict p.schema n.point (Machine.snapshot s)) []
      (no (empty (Joint.audience t (expr k))))) = true) : Usable p s n :=
  usable_select shape (nonempty_guard on) (Joint.positive_menu (nonempty_guard on))

theorem zone_usable {p s n}
    (shape : n.offer = .select History.author chooseZone) : Usable p s n :=
  usable_select shape positive_lit positive_origins

theorem virtual_usable {p s n}
    (shape : n.offer = .select History.author areaOffer) : Usable p s n :=
  usable_select shape positive_lit (positive_collect (by decide) positive_lit)

end Rule.Event.Evidence
