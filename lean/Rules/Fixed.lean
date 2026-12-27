import Rules.Round
import Rules.Invariant

/-! F2 经协议入口到任意可达前缀的字段覆盖及 F9 制作恒定性。 -/
namespace Rule.Invariant
open Machine Space.Cost Space.Safety

def Shape (r : Row) := r.map fun (k,v) => (k,v.ty)
def LayoutOf (σ : Schema) := σ.map fun f => (f.name,f.ty)
def Good (r : Row) := r.all (fun (_,x) => x.valid) = true

theorem covered_of_shape {r : Row} {σ : Schema} (same : Shape r = LayoutOf σ)
    (good : Good r) : Covers σ r := by
  induction σ generalizing r with
  | nil => simp [Covers]
  | cons f fs ih =>
    cases r with
    | nil => simp [Shape,LayoutOf] at same
    | cons e r =>
      obtain ⟨k,v⟩ := e
      simp only [Shape,LayoutOf,List.map_cons,List.cons.injEq,Prod.mk.injEq] at same
      simp only [Good,List.all_cons,Bool.and_eq_true] at good
      obtain ⟨⟨rfl,t⟩,rest⟩ := same
      intro j d found
      by_cases eq : j = f.name
      · subst j
        simp only [List.find?_cons,beq_self_eq_true,if_true,Option.some.injEq] at found
        subst d
        exact ⟨v,by simp,t,good.1⟩
      · simp [List.find?_cons,Ne.symm eq] at found
        have neq : (j == f.name) = false := by simp [eq]
        simpa [List.lookup_cons,neq] using ih rest good.2 j d found

theorem write_locked {p : Program} {k : String} (locked : ∀ pt, allow p.schema pt k = none)
    {s l t} (edge : step p s l = .ok t) : t.now.lookup k = s.now.lookup k := by
  obtain ⟨n,_,_,h⟩ := edge_iff.mp edge
  unfold execute at h
  obtain ⟨_,_,h⟩ := ok_bind h
  obtain ⟨⟨r,u⟩,ok,h⟩ := ok_bind h
  obtain ⟨_,_,h⟩ := ok_bind h
  obtain ⟨⟨_,_⟩,_,h⟩ := ok_bind h
  obtain ⟨_,_,h⟩ := ok_bind h
  obtain ⟨_,_,h⟩ := ok_bind h
  obtain ⟨_,_,h⟩ := ok_bind h
  cases h
  unfold executePatch at ok
  obtain ⟨_,_,ok⟩ := ok_bind ok
  obtain ⟨_,a,ok⟩ := ok_bind ok
  obtain ⟨_,_,ok⟩ := ok_bind ok
  obtain ⟨_,_,ok⟩ := ok_bind ok
  obtain ⟨_,b,ok⟩ := ok_bind ok
  cases ok
  exact ((install_frame b).2.2 k (.inr (locked _))).trans ((install_frame a).2.2 k (.inr (locked _)))

theorem no_config_write (app access) (k : String) (mem : k ∈ Casting.layout.map Prod.fst) (pt : Nat) :
    allow (Flow.fieldsFor app access) pt k = none := by
  let reads := access.flatMap fun (p,_) => [(p,View.now),(p,View.frozen),(p,View.past)]
  let fixed := Casting.layout.map fun (i,t) => Field.mk i t reads []
  have hit : (fixed.find? (·.name == k)).isSome := by
    obtain ⟨⟨j,t⟩,h,rfl⟩ := List.mem_map.mp mem
    exact List.find?_isSome.mpr ⟨⟨j,t,reads,[]⟩,List.mem_map.mpr ⟨(j,t),h,rfl⟩,by simp⟩
  cases found : fixed.find? (·.name == k) with
  | none => simp [found] at hit
  | some f =>
    obtain ⟨⟨j,t⟩,_,rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some found)
    unfold allow Flow.fieldsFor
    rw [List.find?_append,found]
    rfl

theorem shape_fields (app access) :
    LayoutOf (Flow.fieldsFor app access) = Casting.layout ++ Shape app := by
  simp [LayoutOf,Flow.fieldsFor,Shape,List.map_map,Function.comp_def]

theorem install_covers {σ pt s xs u} (cov : Covers σ s.now) (h : install σ pt s xs = .ok u) :
    Covers σ u.now := by
  induction xs generalizing s with
  | nil => cases h; exact cov
  | cons a xs ih =>
    obtain ⟨k,v⟩ := a
    rw [install] at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    rename_i _ hv
    obtain ⟨allowed,good,after,_,_,_,same⟩ := put_scope hv
    obtain ⟨field,found,ty⟩ := writable allowed
    refine ih ?_ h
    intro j f hit
    by_cases eq : j = k
    · subst j; rw [found] at hit; cases hit
      exact ⟨v,after,ty,good⟩
    · rw [same j eq]
      exact cov _ _ hit

private theorem empty_ok (k : Kind) (t : Ty) : (V.many k t []).valid = true := by
  cases k <;> simp [V.valid,V.pack,arrange,Space.uniq]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2200000 in
theorem base_good : Good (Flow.seed ++ Round.extra) := by
  unfold Good
  simp only [Flow.seed, Round.extra,Deal.initial,Finale.initial,Flow.auxiliary,Round.initial,
    Round.cycleRow, Round.openRow, Round.actRow, Round.forcedRow, Dusk.initial, Friendly.initial,
    Round.agenda,Event.initial,List.all_append,List.all_cons,List.all_nil,empty_ok,Bool.true_and,
    Bool.and_true]
  simp [V.valid,V.pack,arrange,Space.uniq]

theorem prepared_covers {r} (ok : Casting.compatibleRow r = true) :
    Covers Round.program.schema (r ++ Flow.seed ++ Round.extra) := by
  simp only [Casting.compatibleRow,Bool.and_eq_true,beq_iff_eq] at ok
  have same : Shape (r ++ Flow.seed ++ Round.extra) = LayoutOf Round.program.schema := by
    rw [List.append_assoc]
    change _ = LayoutOf (Flow.fieldsFor _ _)
    rw [shape_fields]
    simp only [Shape,List.map_append,ok.1]
  have good : Good (r ++ Flow.seed ++ Round.extra) := by
    rw [List.append_assoc]
    unfold Good
    rw [List.all_append,ok.2]
    exact base_good
  exact covered_of_shape same good

theorem initial_full {c first} (h : Flow.beginGame Round.program Round.extra c = .ok first) :
    Complete Round.program.schema (snapshot first) := by
  unfold Flow.beginGame at h
  obtain ⟨r,hr,h⟩ := ok_bind h
  obtain ⟨_,_,h⟩ := ok_bind h
  obtain ⟨_,edge,h⟩ := ok_bind h
  cases h
  have cov := prepared_covers ((Casting.legal_iff c r).mp hr).2.1
  have now := install_covers cov edge
  exact ⟨now,now,by simp [snapshot]⟩

theorem fixed_lookup {r : Row} (legal : Casting.compatibleRow r = true) {k}
    (mem : k ∈ Casting.layout.map Prod.fst) : ∃ v, r.lookup k = some v := by
  simp only [Casting.compatibleRow,Bool.and_eq_true,beq_iff_eq] at legal
  rw [← legal.1] at mem
  simp only [List.map_map,Function.comp_def] at mem
  clear legal
  induction r with
  | nil => simp at mem
  | cons x xs ih =>
    obtain ⟨j,v⟩ := x
    by_cases eq : k = j
    · subst k; simp
    · have ne : (k == j) = false := by simp [eq]
      rw [List.lookup_cons,ne]
      exact ih (by simpa [eq] using mem)

theorem config_at_start {c first r} (h : Flow.beginGame Round.program Round.extra c = .ok first)
    (legal : Casting.parse c = .ok r) {k} (mem : k ∈ Casting.layout.map Prod.fst) :
    first.now.lookup k = r.lookup k := by
  unfold Flow.beginGame at h
  obtain ⟨r',hr,h⟩ := ok_bind h
  rw [legal] at hr
  cases hr
  obtain ⟨_,_,h⟩ := ok_bind h
  obtain ⟨_,edge,h⟩ := ok_bind h
  cases h
  have keep := (install_frame edge).2.2 k (.inr (no_config_write _ _ _ mem 0))
  obtain ⟨v,hv⟩ := fixed_lookup ((Casting.legal_iff c r).mp legal).2.1 mem
  simp only [List.lookup_append,hv,Option.or] at keep
  exact keep.trans hv.symm

theorem config_at_reach {c first r s} (h : Flow.beginGame Round.program Round.extra c = .ok first)
    (legal : Casting.parse c = .ok r) (reach : Reach Round.program first s)
    {k} (mem : k ∈ Casting.layout.map Prod.fst) : s.now.lookup k = r.lookup k := by
  induction reach with
  | initial => exact config_at_start h legal mem
  | extend _ edge ih => exact (write_locked (p := Round.program) (no_config_write _ _ _ mem) edge).trans ih

theorem reachable_layout {c first s} (h : Flow.beginGame Round.program Round.extra c = .ok first)
    (reach : Reach Round.program first s) : Complete Round.program.schema (snapshot s) ∧
    Tape (graph Round.program) (pcAt "首队长") s.log s.pc := typed_tape h (initial_full h) reach

theorem decision_switch {c first r s} (h : Flow.beginGame Round.program Round.extra c = .ok first)
    (legal : Casting.parse c = .ok r) (reach : Reach Round.program first s) :
    s.now.lookup "d" = r.lookup "d" ∧ s.now.lookup "dProvided" = r.lookup "dProvided" ∧
    s.now.lookup "m" = r.lookup "m" :=
  ⟨config_at_reach h legal reach (by decide),config_at_reach h legal reach (by decide),
    config_at_reach h legal reach (by decide)⟩

end Rule.Invariant
