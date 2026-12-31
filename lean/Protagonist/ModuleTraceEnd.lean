import Protagonist.ModuleHop

/-! 第一次换相若缺失就保留到实际前缀末点。换相可见时，以其所属整步
    的源状态为本段结束状态，不把出口盘差及其后消息并入正文。 -/
namespace Joint.ModuleSupport.Delta
open Rule Machine Origin
set_option maxRecDepth 19000
set_option maxHeartbeats 1500000

def restBody (xs : List Read) := xs.takeWhile (!·.changed)
def nextChange (xs : List Read) := xs.find? Read.changed

theorem rest_split (xs : List Read) :
    Unchanged (restBody xs) ∧
      ((nextChange xs = none ∧ xs = restBody xs) ∨
       ∃ r tail, nextChange xs = some r ∧ r.changed = true ∧ xs = restBody xs ++ r :: tail) := by
  induction xs with
  | nil => simp [restBody,nextChange,Unchanged]
  | cons x xs ih =>
    cases shift : x.changed with
    | true =>
      simp [restBody,nextChange,Unchanged,List.takeWhile_cons,List.find?_cons,shift]
    | false =>
      have head : restBody (x::xs) = x :: restBody xs := by
        simp [restBody,List.takeWhile_cons,shift]
      have next : nextChange (x::xs) = nextChange xs := by
        simp [nextChange,List.find?_cons,shift]
      rw [head,next]
      refine ⟨List.forall_mem_cons.mpr ⟨by simp [shift],ih.1⟩,?_⟩
      rcases ih.2 with ⟨no,all⟩|⟨r,tail,some,yes,eq⟩
      · exact Or.inl ⟨no,congrArg (x :: ·) all⟩
      · exact Or.inr ⟨_,_,some,yes,congrArg (x :: ·) eq⟩

variable {j : Lean.Json} {a : String} {root s t u x : State}
  {xs ys middle late : List Read} {r : Read} {o : Option Read}

def Ending (a : String) (t x : State) (late : List Read) (o : Option Read) :=
  (o = none ∧ late = [] ∧ t = x) ∨
  (∃ r y rest, o = some r ∧ Hop a x y (late ++ r :: rest) ∧ Reach Round.program y t ∧
    SeenPanel x y a r ∧ r.changed = true ∧ Silent late ∧ Silent rest)

theorem Ending.chain (endAt : Ending a t x late o) :
    Contiguous (Received x a) late (Received x a) := by
  rcases endAt with ⟨_,rfl,_⟩|⟨r,_,_,_,hop,_,seen,_⟩
  · exact .nil _
  · exact seen.before ▸ hop.chain.cut.1

theorem Trace.stop (path : Trace a u t xs)
    (init : Flow.beginGame Round.program Round.extra j = .ok root)
    (reach : Reach Round.program root u) (safe : Intact root) :
    ∃ x middle late, Trace a u x middle ∧ Ending a t x late (nextChange xs) ∧
      restBody xs = middle ++ late ∧ Unchanged (middle ++ late) := by
  obtain ⟨stable,rest⟩ := rest_split xs
  rcases rest with ⟨no,all⟩|⟨r,tail,some,yes,eq⟩
  · refine ⟨t,xs,[],path,Or.inl ⟨no,rfl,rfl⟩,?_,?_⟩
    · rw [List.append_nil];exact all.symm
    · rw [List.append_nil,all];exact stable
  obtain ⟨x,y,middle,more,late,rest,walk,hop,ending,body,_⟩ := path.cut eq
  have place := walk.after reach
  have mem : r ∈ late ++ r :: rest := by simp
  have kind := hop.changed mem yes
  have point := (hop.panel init place safe mem kind).2
  exact ⟨x,middle,late,walk,Or.inr ⟨_,_,_,some,hop,ending.reach,point,yes,
    hop.around init place safe kind⟩,body,body ▸ stable⟩

theorem past_suffix (stable : Unchanged xs) (ys : List Read) :
    restBody (xs ++ ys) = xs ++ restBody ys ∧ nextChange (xs ++ ys) = nextChange ys := by
  constructor
  · exact List.takeWhile_append_of_pos (fun x m => by simp [Bool.eq_false_iff.mpr (stable x m)])
  · rw [nextChange,List.find?_append,List.find?_eq_none.mpr stable]
    rfl

end Joint.ModuleSupport.Delta
