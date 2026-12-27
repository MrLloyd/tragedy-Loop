import HistoryRules.Batch
import HistoryRules.Frame
import HistoryRules.Guide

/-! B1。对任意建议器逐条验证，允许在预算用尽之前命中。 -/
namespace HistoryRules
open Lean Rule Rule.Machine Inverse Inverse.Incremental

def plan : Plan := ⟨stepFields,related_child,related_back,suggest⟩

structure Stepper (α : Type) where
  initial : α
  apply : State → Label → α → Result State × α × Nat
  checked : ∀ s l m, (apply s l m).1 = step Round.program s l

variable {a : Audience} {h : String} {α : Type}

structure Trail (α : Type) where
  proofFields : Result (Option Fields)
  mem : α
  reused : Nat := 0

private def propose (p : Plan) (a : Audience) (h : String) (s : State) : Option Label := do
  let n ← (← (normalize Round.program s).toOption)
  p.guide a h s n

private def extend (fs : Fields) (z : Trail α) (n : Nat) : Trail α :=
  ⟨z.proofFields.map (Option.map fun g => compact (fs ++ g)),z.mem,n+z.reused⟩

def probe (p : Plan) (op : Stepper α) (h : String) (x : Incremental.Node a)
    (m : α) : Nat → Trail α
  | 0 => ⟨.ok none,m,0⟩
  | b+1 =>
    match propose p a h x.state with
    | none => ⟨.ok none,m,0⟩
    | some l =>
      let (st,mem,n) := op.apply x.state l m
      match st with
      | .error _ => ⟨.ok none,mem,n⟩
      | .ok u =>
        let y := node a x.w u
        match y.view with
        | .error err => ⟨.error err,mem,n⟩
        | .ok v =>
          if v = h then ⟨.ok (some (compact (p.fields x.state ++ viewFields))),mem,n⟩
          else extend (p.fields x.state) (probe p op h y mem b) n

theorem probe_valid (p : Plan) (op : Stepper α) {x : Incremental.Node a}
    {m : α} {b : Nat} {fs : Fields} (ok : (probe p op h x m b).proofFields = .ok (some fs)) :
    Valid a h x.state b ⟨true,fs,none,{guided := 1}⟩ := by
  induction b generalizing x m fs with
  | zero => simp [probe] at ok
  | succ b ih =>
    rw [probe] at ok
    cases lq : propose p a h x.state with
    | none => simp [lq] at ok
    | some l =>
      cases eq : op.apply x.state l m with
      | mk st z =>
        obtain ⟨mem,n⟩ := z
        cases st with
        | error => simp [lq,eq] at ok
        | ok u =>
          have mbr : u ∈ children Round.program x.state := by
            apply child_iff.mpr
            exact ⟨l,by rw [← op.checked _ _ m,eq]⟩
          cases ve : (node a x.w u).view with
          | error => simp [lq,eq,ve] at ok
          | ok v =>
            by_cases isHit : v = h
            · simp only [lq,eq,ve,if_pos isHit,Except.ok.injEq,Option.some.injEq] at ok
              subst fs
              intro ks sub t r d
              have sf : p.fields x.state ⊆ ks := fun _ m =>
                sub (mem_compact.mpr (List.mem_append_left _ m))
              have vf : viewFields ⊆ ks := fun _ m =>
                sub (mem_compact.mpr (List.mem_append_right _ m))
              obtain ⟨w,nw,rw⟩ := p.forward sf r mbr
              have seen : observeHistory a d w = .ok h := by
                rw [← related_view x.w.config d rw vf, ← isHit]
                exact ve
              rw [possible_next]
              exact iff_of_true rfl (.inr ⟨w,nw,0,Nat.zero_le _,w,by simp [layer],seen⟩)
            · simp only [lq,eq,ve,if_neg isHit,extend] at ok
              cases recE : (probe p op h (node a x.w u) mem b).proofFields with
              | error => rw [recE] at ok; contradiction
              | ok g =>
                rw [recE] at ok
                cases g with
                | none => cases ok
                | some gs =>
                  cases ok
                  intro ks sub t r d
                  have sf : p.fields x.state ⊆ ks := fun _ m =>
                    sub (mem_compact.mpr (List.mem_append_left _ m))
                  have sub' : gs ⊆ ks := fun _ m =>
                    sub (mem_compact.mpr (List.mem_append_right _ m))
                  obtain ⟨w,nw,rw⟩ := p.forward sf r mbr
                  rw [possible_next]
                  exact iff_of_true rfl (.inr ⟨w,nw,(ih recE ks sub' w rw d).mp rfl⟩)

def route (p : Plan) (op : Stepper α) (h : String) (x : Incremental.Node a)
    (b : Nat) (mem : α) : Reply a × α × Nat :=
  if (base x.view h).hit then (keep x b (base x.view h),mem,0)
  else if (base x.view h).error.isSome then (walk p h x b,mem,0)
  else
    let z := probe p op h x mem b
    let result := match z.proofFields with
      | .ok (some fs) => keep x b ⟨true,fs,none,{guided := 1}⟩
      | .ok none => walk p h x b
      | .error err => reportError (walk p h x b) err
    (result,z.mem,z.reused)

theorem route_ok (p : Plan) (op : Stepper α) (h : String) (x : Incremental.Node a)
    (b : Nat) (mem : α) : Correct h x b (route p op h x b mem).1 := by
  unfold route
  split
  next yes => exact keep_ok _ _ (base_yes x h b yes)
  next =>
    split
    · exact walk_ok p h x b
    · dsimp only
      split
      next fs eq => exact keep_ok _ _ (probe_valid p op eq)
      next => exact walk_ok p h x b
      next =>
        have w := walk_ok p h x b
        exact ⟨w.valid,w.future⟩

def makeWorker (p : Plan) (op : Stepper α) : Worker α :=
  ⟨op.initial,route p op,route_ok p op⟩

end HistoryRules
