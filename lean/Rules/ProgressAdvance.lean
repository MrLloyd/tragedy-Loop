import Rules.ProgressLimits

namespace Rule.Progress
open Casting Deal Deal.Evidence Rule.Space Rule.Space.Cost Rule.Space.Safety Machine

def nextLoop := E.cond Round.isNext (expr "G5.下一轮") (f "loop")
def requestDay := E.cond Flow.x (f "day") (.n 1)

def loopExit (n : Node) (_g : E) (dest : Target) := match dest with
  | .jump k => n.key == "分流" && (k == "商议" || k == "手下初区")
  | _ => false

def loopControl (n : Node) (g : E) (dest : Target) :=
  (stableField n "loop" && !loopExit n g dest) ||
  (n.point == 83 && singleWrite n "loop" nextLoop &&
    (!loopExit n g dest || sameE g (every [empty Round.winNow,Round.isNext,Flow.hand]) ||
      sameE g (every [empty Round.winNow,Round.isNext,no Flow.hand])))

def dayExit (n : Node) (dest : Target) := match dest with
  | .jump k => n.key == "换日" && k == "登场"
  | _ => false

def dayControl (n : Node) (dest : Target) :=
  (stableField n "day" && !dayExit n dest) ||
  (n.key == "换日" && n.point == 50 && sameE n.guard (no Round.lastDay) &&
    singleWrite n "day" Round.nextDay) ||
  (n.key == "商议" && n.point == 5 &&
    (singleWrite n "day" requestDay || singleWrite n "day" (.n 1))) ||
  (n.key == "复原" && Agree.containsWrite n.effect.pre "day" (expr "G5.置一") &&
    !(n.effect.patch.map Prod.fst).contains "day")

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem time_graph : Round.program.nodes.all (fun n =>
    n.effect.exits.all (fun e => loopControl n e.1 (target e.2) && dayControl n (target e.2))) =
    true := by decide +kernel

def LoopAdvance (s t : State) :=
  loopN s ≤ loopN t ∧ (loopN s ≤ loopsN s → loopN t ≤ loopsN s) ∧
    (s.pc = pcAt "分流" → (t.pc = pcAt "商议" ∨ t.pc = pcAt "手下初区") → loopN s < loopN t)

def DayAdvance (s t : State) :=
  (dayN s ≤ daysN s → 0 < daysN s → dayN t ≤ daysN s) ∧
  (dayN t = 0 → dayN s = 0) ∧
  (s.pc = pcAt "换日" → t.pc = pcAt "登场" → dayN s < dayN t) ∧
  (s.pc ≠ pcAt "商议" → s.pc ≠ pcAt "复原" → dayN s ≤ dayN t)

variable {s t : State} {l : Label} {n : Normal} {env : Row} {g : E} {out : Machine.Exit}

theorem Transit.timing (e : Transit s t l n env g out) :
    loopControl n.node g (target out) = true ∧ dayControl n.node (target out) = true :=
  Bool.and_eq_true_iff.mp (List.all_eq_true.mp (List.all_eq_true.mp time_graph n.node e.mem)
    (g,out) e.entry)

theorem Transit.next_loop (e : Transit s t l n env g out)
    (k : s.pc = pcAt "分流") (dest : t.pc = pcAt "商议" ∨ t.pc = pcAt "手下初区") :
    loopExit n.node g (target out) = true := by
  have addr := same_pc (e.pc.symm.trans k)
  rcases dest with a|a <;> rw [e.jump a] <;> simp [loopExit,addr]

theorem Transit.loop_advance (e : Transit s t l n env g out)
    (full : Complete Round.program.schema (snapshot s)) : LoopAdvance s t := by
  rcases Bool.or_eq_true_iff.mp e.timing.1 with unchanged|write
  · obtain ⟨keep,other⟩ := Bool.and_eq_true_iff.mp unchanged
    have eq : loopN t = loopN s := by simp only [loopN,Invariant.nat,e.unchanged keep]
    exact ⟨by omega,fun h => eq.symm ▸ h,fun k d => by rw [e.next_loop k d] at other; cases other⟩
  simp only [Bool.and_eq_true,beq_iff_eq,Bool.or_eq_true] at write
  obtain ⟨⟨pt,held⟩,rule⟩ := write
  obtain ⟨_,step,actual⟩ := e.write held
  have a : grant Round.program.schema 83 .now "loop" = some .nat := by decide +kernel
  have b : grant Round.program.schema 83 .now "loops" = some .nat := by decide +kernel
  have now := (window a).trans (read_nat full a)
  have limit := (window b).trans (read_nat full b)
  rw [pt] at step
  rcases or_cond step with ⟨next,up⟩|⟨stale,old⟩
  · rw [read_inc time_links.1 now] at up
    cases up
    have lt : loopN s < loopsN s := next_has_time now limit next
    have delta : loopN t = loopN s + 1 := by simp only [loopN,Invariant.nat,actual]
    unfold LoopAdvance
    omega
  · rw [field_now now] at old
    cases old
    have eq : loopN t = loopN s := by simp only [loopN,Invariant.nat,actual]
    refine ⟨by omega,fun h => eq.symm ▸ h,?_⟩
    intro k dest
    have active := e.guard
    rw [pt] at active
    have hit : eval Round.program.library (view 83 s) (env ++ n.env) Round.isNext = .ok (.b true) := by
      rcases rule with (none|a)|b
      · rw [e.next_loop k dest] at none; cases none
      · rw [sameE_eq a] at active
        exact checked_each active _ (List.mem_iff_getElem?.mpr ⟨1,rfl⟩)
      · rw [sameE_eq b] at active
        exact checked_each active _ (List.mem_iff_getElem?.mpr ⟨1,rfl⟩)
    rw [stale] at hit
    cases hit

theorem day_holds {s t} (same : dayN t = dayN s)
    (except : s.pc = pcAt "换日" → t.pc ≠ pcAt "登场") : DayAdvance s t := by
  unfold DayAdvance
  rw [same]
  exact ⟨fun h _ => h,id,fun h e => False.elim (except h e),fun _ _ => Nat.le_refl _⟩

theorem day_restarts {s t} (one : t.now.lookup "day" = some (.n 1))
    (origin : s.pc = pcAt "复原" ∨ s.pc = pcAt "商议") : DayAdvance s t := by
  have val : dayN t = 1 := by simp [dayN,Invariant.nat,one]
  unfold DayAdvance
  rw [val]
  exact ⟨fun _ h => h,fun h => by contradiction,fun k => by
    have impossible : s.pc ≠ pcAt "换日" := by
      rcases origin with a|a <;> rw [a] <;> decide
    exact False.elim (impossible k),fun a b => False.elim (origin.elim b a)⟩

theorem Transit.day_advance (e : Transit s t l n env g out)
    (full : Complete Round.program.schema (snapshot s)) : DayAdvance s t := by
  have shape := e.timing.2
  simp only [dayControl,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at shape
  rcases shape with ((⟨keep,other⟩|⟨⟨⟨_,pt⟩,guard⟩,written⟩)|⟨⟨key,pt⟩,voted⟩)|⟨⟨key,pre⟩,post⟩
  · apply day_holds (by simp only [dayN,Invariant.nat,e.unchanged keep])
    intro name dest
    have a := same_pc (e.pc.symm.trans name)
    simp [e.jump dest,dayExit,a] at other
  · obtain ⟨_,step,actual⟩ := e.write written
    have a : grant Round.program.schema 50 .now "day" = some .nat := by decide +kernel
    have b : grant Round.program.schema 50 .now "days" = some .nat := by decide +kernel
    have now := (window a).trans (read_nat full a)
    have limit := (window b).trans (read_nat full b)
    have active := e.active
    rw [pt,sameE_eq guard] at active
    rw [pt,Round.nextDay,read_inc time_links.2.1 now] at step
    cases step
    have delta : dayN t = dayN s + 1 := by simp only [dayN,Invariant.nat,actual]
    have ne : dayN s ≠ daysN s := by
      intro eq
      change Invariant.nat s.now "day" = Invariant.nat s.now "days" at eq
      rw [eq] at now
      simp [no,Round.lastDay,E.eq,eval.eq_5,eval.eq_4,field_now now,field_now limit,Bind.bind,
        Except.bind,Binary.apply,Unary.apply] at active
    unfold DayAdvance
    omega
  · have src : s.pc = pcAt "商议" := e.pc.trans (congrArg pcAt key)
    rcases voted with choice|always
    · obtain ⟨_,step,actual⟩ := e.write choice
      rw [pt] at step
      rcases or_cond step with ⟨_,same⟩|⟨_,reset⟩
      · have a : grant Round.program.schema 5 .now "day" = some .nat := by decide +kernel
        rw [field_now ((window a).trans (read_nat full a))] at same
        cases same
        exact day_holds (by simp only [dayN,Invariant.nat,actual])
          (by rw [src]; exact fun h => False.elim ((by decide : pcAt "商议" ≠ pcAt "换日") h))
      · rw [E.n,eval.eq_1] at reset
        cases reset
        exact day_restarts actual (.inr src)
    · obtain ⟨_,step,actual⟩ := e.write always
      rw [E.n,eval.eq_1] at step
      cases step
      exact day_restarts actual (.inr src)
  · obtain ⟨_,_,value,actual⟩ := Event.Evidence.pre_lookup e.run (Agree.containsWrite_mem pre)
      (by simpa using post)
    rw [unit_call time_links.2.2,E.n,eval.eq_1] at value
    cases value
    exact day_restarts actual (.inl (e.pc.trans (congrArg pcAt key)))

end Rule.Progress
