import Protagonist.CastAddress

namespace Joint.Fourth.Arrange
open Lean Rule CastStage SlotRelation
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

variable {s : Seed} {g : Input} {d : Digits} {cap i : Nat} {q : Query}
  {xs ys stock spells : List Slot} {as bs : List String}

/-! 旧槽许可会改变排序。按姓名排列同时搬运语义槽和具体来源写法。
    两个同名键换位时原列表已经可用，绝不改变第一个取值。 -/

theorem prod_iff {α β} {a : Family α} {b : Family β} {x y} :
    (a.prod b).describes (x,y) ↔ a.describes x ∧ b.describes y := by
  change (∃ z, a.describes z ∧ ∃ w, b.describes w ∧ (z,w) = (x,y)) ↔ _
  simp

theorem labels_cons {x} :
    (Make.labels stock (x::xs)).describes spells ↔
    ∃ z ys, spells = z::ys ∧ (Make.writing stock x).describes z ∧
      (Make.labels stock xs).describes ys := by
  change (∃ p, ((Make.writing stock x).prod (Make.labels stock xs)).describes p ∧
    p.1 :: p.2 = spells) ↔ _
  constructor
  · rintro ⟨⟨z,ys⟩,hit,rfl⟩
    exact ⟨_,_,rfl,prod_iff.mp hit⟩
  · rintro ⟨z,ys,rfl,ok⟩
    exact ⟨_,prod_iff.mpr ok,rfl⟩

def raw (names : List String) (writes : List Slot) := names.zip (writes.map some)

theorem move_writing (order : as.Perm bs) (len : xs.length = as.length)
    (spell : (Make.labels stock xs).describes spells) :
    ∃ ys zs, ys.Perm xs ∧ (bs.zip ys).Perm (as.zip xs) ∧
      (Make.labels stock ys).describes zs ∧
      ∀ k, (raw bs zs).lookup k = (raw as spells).lookup k := by
  induction order generalizing xs spells with
  | nil => exact ⟨_,_,.refl _,.refl _,spell,fun _ => rfl⟩
  | cons a order ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      obtain ⟨z,ws,rfl,head,tail⟩ := labels_cons.mp spell
      obtain ⟨ys,zs,perm,paired,good,same⟩ := ih (Nat.succ.inj len) tail
      refine ⟨x::ys,z::zs,.cons _ perm,.cons _ paired,
        labels_cons.mpr ⟨_,_,rfl,head,good⟩,?_⟩
      intro k; simp only [raw,List.map_cons,List.zip_cons_cons,List.lookup_cons]
      unfold raw at same;rw [same k]
  | swap a b names =>
    by_cases eq : a = b
    · subst a;exact ⟨_,_,.refl _,.refl _,spell,fun _ => rfl⟩
    cases xs with
    | nil => contradiction
    | cons x tail =>
      cases tail with
      | nil => simp at len
      | cons y xs =>
        obtain ⟨w,_,rfl,xw,rest⟩ := labels_cons.mp spell
        obtain ⟨z,ws,rfl,yz,other⟩ := labels_cons.mp rest
        refine ⟨y::x::xs,z::w::ws,.swap _ _ _,.swap _ _ _,
          labels_cons.mpr ⟨_,_,rfl,yz,labels_cons.mpr ⟨_,_,rfl,xw,other⟩⟩,?_⟩
        intro k
        by_cases same : k = a
        · subst k;simp [raw,List.lookup_cons,beq_eq_false_iff_ne.mpr eq]
        simp [raw,List.lookup_cons,beq_eq_false_iff_ne.mpr same]
  | trans first second ih₁ ih₂ =>
    obtain ⟨ys,zs,perm,paired,good,same⟩ := ih₁ len spell
    obtain ⟨us,vs,pair',both,final,eq⟩ :=
      ih₂ (perm.length_eq.trans (len.trans first.length_eq)) good
    exact ⟨_,_,pair'.trans perm,both.trans paired,final,fun k => (eq k).trans (same k)⟩

theorem permit (len : xs.length = as.length)
    (ok : ∀ a x, (a,x) ∈ as.zip xs → g.allowed g.p.y g.p.x a x.front x.back = true) :
    g.permits as xs = true := by
  induction as generalizing xs with
  | nil => cases xs with
    | nil => rfl
    | cons => contradiction
  | cons a names ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      rw [Input.permits,ok a x List.mem_cons_self,Bool.true_and]
      exact ih (Nat.succ.inj len) (fun _ _ m => ok _ _ (List.mem_cons_of_mem _ m))

end Joint.Fourth.Arrange
