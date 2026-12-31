import Protagonist.ScheduleProtocol

namespace Joint.Fourth
open Lean Rule Machine Session
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

/-- 对齐实际受理的列，消息与选择组分别取前缀。 -/
def Older (b a : Target) : Prop :=
  a.map Joint.View.seat = b.map Joint.View.seat ∧
  ∀ pair ∈ b.zip a, (pair.1.msgs <+: pair.2.msgs) ∧ (pair.1.counts <+: pair.2.counts)

theorem extend_iff {a b : Query} :
    a.extendsOld b = true ↔ a.audience = b.audience ∧ a.header = b.header ∧
      a.headers = b.headers ∧ Older b.target a.target := by
  simp only [Older,Query.extendsOld,List.all_eq_true,Bool.and_eq_true,
    beq_iff_eq,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨⟨x,y⟩,z⟩,w⟩,h⟩
    exact ⟨x,y,z,w,fun k m => ⟨(h k m).1.2,(h k m).2⟩⟩
  rintro ⟨x,y,z,w,h⟩
  refine ⟨⟨⟨⟨x,y⟩,z⟩,w⟩,?_⟩
  generalize b.target = vs at w h ⊢
  generalize a.target = us at w h ⊢
  clear x y z
  induction vs generalizing us with
  | nil => simp
  | cons v vs ih =>
    cases us with
    | nil => simp at w
    | cons u us =>
      simp only [List.map_cons,List.cons.injEq] at w
      simp only [List.zip_cons_cons,List.forall_mem_cons] at h ⊢
      exact ⟨⟨⟨w.1.symm,h.1.1⟩,h.1.2⟩,ih us w.2 h.2⟩

theorem extends_self (q : Query) : q.extendsOld q = true := by
  apply extend_iff.mpr
  refine ⟨rfl,rfl,rfl,rfl,?_⟩
  induction q.target with
  | nil => simp
  | cons v vs ih =>
    simp only [List.zip_cons_cons,List.forall_mem_cons]
    exact ⟨⟨List.prefix_rfl,List.prefix_rfl⟩,ih⟩

theorem Older.trans {a b c} (x : Older a b) (y : Older b c) : Older a c := by
  induction a generalizing b c with
  | nil => exact ⟨y.1.trans x.1,by simp⟩
  | cons u us ih =>
    cases b with
    | nil => simp [Older] at x
    | cons v vs =>
      cases c with
      | nil => simp [Older] at y
      | cons w ws =>
        simp only [Older,List.map_cons,List.cons.injEq,List.zip_cons_cons,
          List.forall_mem_cons] at x y ⊢
        exact ⟨⟨y.1.1.trans x.1.1,y.1.2.trans x.1.2⟩,
          ⟨x.2.1.1.trans y.2.1.1,x.2.1.2.trans y.2.1.2⟩,
          (ih ⟨x.1.2,x.2.2⟩ ⟨y.1.2,y.2.2⟩).2⟩

theorem extends_trans {a b c : Query} (x : b.extendsOld a = true)
    (y : c.extendsOld b = true) : c.extendsOld a = true := by
  obtain ⟨w,x,z,t⟩ := extend_iff.mp x
  obtain ⟨p,q,r,u⟩ := extend_iff.mp y
  exact extend_iff.mpr ⟨p.trans w,q.trans x,r.trans z,t.trans u⟩

end Joint.Fourth
