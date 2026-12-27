import Rules.Certificate
namespace Rule.Invariant
open Machine Round

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

/-- 只分割检查，不分割求值。越过末项的空尾由定义等式核验。 -/
theorem installed_library : check program.schema 0 program.library = .ok () := by
  change check program.schema 0 (program.library.drop 0) = _
  iterate 38
    refine slice_ok (p := program) (len := 8) ?_ ?_
    decide +kernel
  rfl

theorem installed_nodes : legalNodes program 0 := by
  iterate 33
    refine nodes_ok (n := 8) ?_ ?_
    decide +kernel
  intro n member
  change n ∈ ([] : List Node) at member
  contradiction

def budgets := Flow.slots ++ Round.pointBudget

private theorem visible_at {pt : Nat} (mem : pt ∈ budgets.map Prod.fst) :
    readable program pt = true := by
  obtain ⟨⟨i,names⟩,e,rfl⟩ := List.mem_map.mp mem
  apply List.all_eq_true.mpr
  intro f member
  let views := budgets.flatMap fun (p,_) => [(p,View.now),(p,View.frozen),(p,View.past)]
  have same : f.read = views := by
    change f ∈ Flow.fieldsFor _ budgets at member
    rw [Flow.fieldsFor,List.mem_append] at member
    rcases member with left|right
    · obtain ⟨⟨_,_⟩,_,rfl⟩ := List.mem_map.mp left; rfl
    · obtain ⟨⟨_,_⟩,_,rfl⟩ := List.mem_map.mp right; rfl
  rw [same]
  apply List.all_eq_true.mpr
  intro w _
  apply List.contains_iff_mem.mpr
  exact List.mem_flatMap.mpr ⟨(i,names),e,by cases w <;> simp⟩

theorem installed_permissions : (0::points program).all (readable program) = true := by
  have covered : (0::points program).all (budgets.map Prod.fst).contains = true := by decide +kernel
  exact List.all_eq_true.mpr fun pt mem =>
    visible_at (List.contains_iff_mem.mp (List.all_eq_true.mp covered pt mem))

theorem installed_verify : verify program = .ok () :=
  verified installed_library (by decide +kernel) installed_permissions installed_nodes

end Rule.Invariant
