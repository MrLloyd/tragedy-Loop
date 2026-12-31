import Protagonist.FourthReady
namespace Joint.Fourth.Wire
open Lean Rule Machine Session CastStage EntrySources SlotRelation CastWire
set_option maxRecDepth 24000
set_option maxHeartbeats 1800000
variable {j : Json} {r : Row}

/-- 任意成功解码行都只按正式顺序读取以下键，包括 d 的存在位。 -/
def keys := ["m","seats","talk","special","loops","days","calendar","d","dProvided",
   "title","y","x","roster"] ++ Casting.extras.map (fun w => "extra." ++ w.1)

theorem extra_keys {f : String × Ty → Result (String × V)} {l : List (String × Ty)} {x : Row}
    (ok : l.mapM f = .ok x)
    (each : ∀ k t v, f (k,t) = .ok v → v.1 = "extra." ++ k) :
    x.map Prod.fst = l.map (fun w => "extra." ++ w.1) := by
  induction l generalizing x with
  | nil => cases ok; rfl
  | cons a as ih =>
    obtain ⟨k,t⟩ := a
    rw [List.mapM_cons] at ok
    obtain ⟨v,left,ok⟩ := SlotBridge.bindOK.mp ok
    obtain ⟨ys,right,ok⟩ := SlotBridge.bindOK.mp ok
    cases ok
    rw [List.map_cons,each _ _ _ left,ih right]
    rfl

theorem shape (ok : Casting.decode j = .ok r) : r.map Prod.fst = keys := by
  unfold Casting.decode at ok
  obtain ⟨_,_,ok⟩ := SlotBridge.bindOK.mp ok
  split at ok
  rotate_left
  · cases ok
  iterate 7 obtain ⟨_,_,ok⟩ := SlotBridge.bindOK.mp ok
  obtain ⟨other,extra,ok⟩ := SlotBridge.bindOK.mp ok
  repeat' obtain ⟨_,_,ok⟩ := SlotBridge.bindOK.mp ok
  cases ok
  simp only [List.map_append,List.map_cons,List.map_nil]
  have more := extra_keys extra
  have same := more (by
    intro k t v h
    obtain ⟨_,_,h⟩ := SlotBridge.bindOK.mp h
    cases h
    rfl)
  rw [same]
  rfl

theorem fields {x y : Row} (all : x.map Prod.fst = y.map Prod.fst)
    (once : (x.map Prod.fst).Nodup)
    (same : ∀ k ∈ x.map Prod.fst, x.lookup k = y.lookup k) : x = y := by
  induction x generalizing y with
  | nil =>
    cases y <;> simp_all
  | cons a xs ih =>
    obtain ⟨k,v⟩ := a
    cases y with
    | nil => cases all
    | cons b ys =>
      obtain ⟨z,w⟩ := b
      simp only [List.map_cons,List.cons.injEq] at all
      obtain ⟨rfl,rest⟩ := all
      simp only [List.map_cons,List.nodup_cons] at once
      have here := same k List.mem_cons_self
      simp only [List.lookup_cons,beq_self_eq_true,↓reduceIte,Option.some.injEq] at here
      subst w
      apply congrArg (List.cons (k,v))
      apply ih rest once.2
      intro a mem
      have no : a ≠ k := by rintro rfl; exact once.1 mem
      have later := same a (List.mem_cons_of_mem _ mem)
      simpa [List.lookup_cons,beq_eq_false_iff_ne.mpr no] using later

theorem read_iff {u : Json} {x y : Row}
    (left : Casting.decode j = .ok x) (right : Casting.decode u = .ok y) :
    Casting.decode j = Casting.decode u ↔ ∀ k ∈ keys, x.lookup k = y.lookup k := by
  rw [left,right,Except.ok.injEq]
  refine ⟨fun eq _ _ => by rw [eq],fun same => ?_⟩
  apply fields ((shape left).trans (shape right).symm)
  · rw [shape left]
    decide
  rw [shape left]
  exact same

end Joint.Fourth.Wire
