import Calculus.Access
import Std.Data.HashSet.Lemmas

namespace Rule

/-- 每次投影只为历史可读字段构造一次查询表。表在本次投影结束后丢弃。 -/
def readIndex (σ : Schema) (p : Nat) (w : View) : Std.HashSet String :=
  (∅ : Std.HashSet String).insertMany
    ((σ.map Field.name).filter fun k => (grant σ p w k).isSome)

theorem readIndex_exact (σ : Schema) (p : Nat) (w : View) (k : String) :
    (readIndex σ p w).contains k = (grant σ p w k).isSome := by
  apply Bool.eq_iff_iff.mpr
  simp only [readIndex,Std.HashSet.contains_insertMany_list]
  simp
  intro ok
  unfold grant at ok
  cases h : σ.find? (·.name == k) with
  | none => rw [h] at ok; contradiction
  | some f =>
    have matchKey := List.find?_some h
    exact ⟨f,List.mem_of_find?_eq_some h,beq_iff_eq.mp matchKey⟩

def projectAll (σ : Schema) (p : Nat) (s : Snapshot) : Snapshot :=
  let allowed := readIndex σ p .past
  ⟨visibleRow σ p .now s.now,visibleRow σ p .frozen s.frozen,
    s.past.map (fun r => r.filter (fun a => allowed.contains a.1)),
    (σ.filter fun f => allowed.contains f.name).map (fun f => (f.name,f.ty))⟩

@[csimp] theorem restrict_eq_projectAll : @restrict = @projectAll := by
  funext σ p s
  simp [restrict,projectAll,visibleRow,readIndex_exact]
end Rule

