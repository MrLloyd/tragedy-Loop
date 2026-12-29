import Protagonist.SlotFields
import Space.SafetySnapshot

namespace Joint.SlotReads
open Rule Rule.Casting Rule.Space.Safety SlotValid SlotRelation

set_option maxHeartbeats 3000000

/-- 制作布局逐项只授权当前视图，查找保持首次命中。 -/
theorem granted (xs : Layout) {w k t}
    (h : grant (xs.map fun (n,u) => ⟨n,u,[(0,.now)],[]⟩) 0 w k = some t) :
    w = .now ∧ xs.lookup k = some t := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    obtain ⟨n,u⟩ := a
    by_cases e : n = k
    · subst n
      cases w <;> simp [grant,List.find?_cons,guard,failure] at h ⊢
      exact h
    · have ne : (k == n) = false := by simp [Ne.symm e]
      simp only [List.lookup_cons,ne,Bool.false_eq_true,if_false]
      apply ih
      simpa [grant,List.find?_cons,e] using h

theorem readable {r} (h : compatibleRow r = true) : Readable schema 0 (view r) := by
  intro w k t hg
  obtain ⟨rfl,hk⟩ := granted layout hg
  obtain ⟨x,hx,ht⟩ := SlotFields.typed h hk
  simp only [view,readAt,restrict,visible_lookup hg,hx]
  exact ⟨x,rfl,ht⟩

/-- 正式库闭合及字段可读保证单位调用全定义，包含未进入的条件分支。 -/
theorem total {r} (h : Valid r) {k t e ds}
    (loc : locate k library = some (pureDef k t e,ds)) :
    Returns (Formal.read r k) t := by
  have hc := (checks h).1
  obtain ⟨x,he,ht,hv⟩ := library_total (readable h.1) (check_sound hc)
    _ _ _ loc (.b true) ⟨rfl,rfl⟩
  exact ⟨x,(root loc).mpr ⟨hc,rfl,rfl,he,hv,ht⟩,ht,hv⟩

/-- 识别获配右列的原值，同时保留左列及实际比较。 -/
theorem stock {r} (h : Valid r) :
    ∃ i us vs,
      eval (castDef :: deps) (view r) unitRow SlotBridge.allocationRows =
        .ok (.many i slotT us) ∧
      Formal.read r "F2.槽" = .ok (.many .seq slotT vs) ∧
      Elements vs slotT ∧
      Binary.apply .eq (.pack .bag slotT us) (.pack .bag slotT vs) = .ok (.b true) := by
  have loc : locate "F2.槽" library = some (SlotRows.stockDef,SlotRows.tailLib) := rfl
  obtain ⟨x,hx,tx⟩ := total h loc
  obtain ⟨i,j,t,us,vs,hu,hv,eq⟩ := allocation h
  have he := ((SlotRows.right r x).mp hx).2.1
  rw [hv] at he
  cases he
  obtain ⟨rfl,rfl⟩ := Ty.many.inj tx.1
  exact ⟨i,us,vs,hu,hx,members tx,eq⟩

theorem givenRead {r} (h : Valid r) :
    ∃ ys, Formal.read r "F2.自带身份" = .ok (.many .seq roleT ys) ∧ Elements ys roleT := by
  have loc : locate "F2.自带身份" library =
      some (pureDef "F2.自带身份" (seqT roleT) suppliedExpr,assignment.drop 5 ++ catalog) := rfl
  obtain ⟨x,hx,tx⟩ := total h loc
  have ht := tx.1
  cases x <;> try contradiction
  cases ht
  exact ⟨_,hx,members tx⟩

/-- 不经 Formal.load，由右列的有效性反传至左列。 -/
theorem columns {r} (h : Valid r) :
    ∃ us vs, SlotBridge.readRows r = .ok (.many .seq slotT us) ∧
      Formal.read r "F2.槽" = .ok (.many .seq slotT vs) ∧ us.Perm vs := by
  obtain ⟨j,us,vs,a,b,c⟩ := SlotRows.raw h
  obtain ⟨_,_,_,_,hr,_⟩ := stock h
  obtain ⟨_,he,hv,_⟩ := (SlotRows.right _ _).mp hr
  rw [b] at he
  cases he
  obtain ⟨p,ok⟩ := SlotRows.transfer c hv
  refine ⟨_,_,?_,hr,p⟩
  have loc : locate "左列" (SlotRows.leftDef :: library) =
      some (SlotRows.leftDef,library) := rfl
  exact (root loc).mpr ⟨SlotRows.extraCheck h,rfl,rfl,a,ok,rfl⟩

/-- 实参固定后，两次读数与解码使用同一原行。 -/
theorem inventory {r m p} (h : Valid r) (ha : SlotFields.Args r m p) :
    ∃ q vs ys, Make.loadSlots m p = .ok q ∧
      Formal.read r "F2.槽" = .ok (.many .seq slotT vs) ∧
      Formal.read r "F2.自带身份" = .ok (.many .seq roleT ys) ∧
      vs.mapM Make.slot = .ok q.slots ∧
      q.outsiders = (Make.identities m).filter (fun n =>
        !(ys.contains (.key "身份" n)) && !(m == "BTX+" && n == "因果残片")) := by
  obtain ⟨_,_,vs,_,hs,_⟩ := stock h
  obtain ⟨ys,hg,_⟩ := givenRead h
  obtain ⟨q,hq⟩ := SlotFields.loadSlots_of_reads h.1 ha hs hg
  obtain ⟨_,_,hr,hd,_⟩ := SlotFields.inventory h.1 ha hq
  rw [hs] at hr
  cases hr
  refine ⟨q,vs,ys,hq,hs,hg,hd,?_⟩
  obtain ⟨a,b⟩ := SlotFields.bothReads (SlotFields.atCall h.1 ha)
  rw [a] at hs
  rw [b] at hg
  unfold Formal.read at hs hg
  unfold Make.loadSlots at hq
  simp only [hs,hg,Bind.bind,Except.bind,hd,Pure.pure,Except.pure,Except.ok.injEq] at hq
  exact (congrArg Structure.outsiders hq).symm

theorem loaded {r} (h : Valid r) :
    ∃ m p q vs, SlotFields.Args r m p ∧ Make.loadSlots m p = .ok q ∧
      Formal.read r "F2.槽" = .ok (.many .seq slotT vs) ∧ vs.mapM Make.slot = .ok q.slots := by
  obtain ⟨m,y,x,b,a,ha,_⟩ := SlotFields.arguments h.1
  obtain ⟨q,vs,_,hq,hs,_,hd,_⟩ := inventory h ha
  exact ⟨m,_,q,vs,ha,hq,hs,hd⟩

theorem load {r} (h : Valid r)
    (remaining : ∀ ns : List String,
      Formal.read r "F1.A" = .ok (.many .seq cardT (ns.map (V.key "卡"))) →
      ns.contains "临时工？" = false ∧
      ∃ ps, Formal.values r = .ok ps ∧ ps.map Prod.fst = ns.filter Make.ordinary)
    (allow : AllowSlot) : ∃ g xs, Formal.load r allow = .ok (g,xs) := by
  obtain ⟨_,_,_,_,hs,_⟩ := stock h
  obtain ⟨_,hg,_⟩ := givenRead h
  exact SlotFields.load h hs hg remaining allow

end Joint.SlotReads
