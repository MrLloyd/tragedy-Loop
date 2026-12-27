import Proof.Loop
namespace Forward

private theorem missing_plot (xs : List String) (h : xs.length ≤ 2) :
    ¬ (xs.contains "LL.R10" = true ∧ xs.contains "LL.R11" = true ∧ xs.contains "LL.R8" = true) := by
  match xs with
  | [] => decide
  | [_] | [_,_] =>
    simp only [List.contains_iff_mem,List.mem_cons,List.not_mem_nil,or_false]
    rintro ⟨x,y,z⟩
    all_goals try cases x <;> cases y <;> cases z
    all_goals subst_vars <;> simp_all
  | _::_::_::_ => simp at h

set_option maxRecDepth 2000 in
set_option maxHeartbeats 1000000 in
theorem eligible_nonempty {c : Config} (valid : c.Valid) (p : Core) :
    heroes.filter (!(p.traitors c).contains ·) ≠ [] := by
  have r := valid.2.2.2.2.1
  simp only [Config.rulesOK,Bool.and_eq_true,beq_iff_eq] at r
  have h := missing_plot c.x (by have := r.1.1.1; split at this <;> omega)
  generalize ht : p.traitors c = ts
  simp only [Core.traitors] at ht
  split at ht
  · subst ts; decide
  generalize a : c.x.contains "LL.R10" = u at *
  generalize b : c.x.contains "LL.R11" = v at *
  generalize d : c.x.contains "LL.R8" = w at *
  -- 字母双射仅有六种，三种内奸规则至多出现两种。
  cases ho : p.letters with
  | none => simp [ho] at ht; subst ts; decide
  | some o =>
    cases o <;> simp only [ho,Option.map,Option.getD,LetterOrder.letters,heroes,List.zip_cons_cons,
      List.zip_nil_left,List.filterMap_nil,List.filterMap_cons,show ("A" == "A") = true by decide,
      show ("B" == "A") = false by decide,show ("C" == "A") = false by decide,
      show ("B" == "B") = true by decide,show ("C" == "B") = false by decide,
      Bool.false_eq_true,if_true,if_false,a,b,d] at ht
    all_goals subst ts
    all_goals cases u <;> cases v <;> cases w <;> first | decide | exact False.elim (h ⟨rfl,rfl,rfl⟩)

theorem branch_winner {c : Config} (valid : c.Valid) (p : Core)
    (lock : ∀ w, p.lock = some w → w ≠ []) :
    ∀ w, outcome (branch c p).1 = some w →
      w ≠ [] ∧ ∀ u, p.lock = some u → u = w := by
  have pool := eligible_nonempty valid p
  simp only [branch,Id.run,finish]
  repeat first | split | solve | simp_all [outcome]

theorem lock_nonempty (p : Core) (c : Config) (ok : ∀ w, p.lock = some w → w ≠ []) :
    ∀ w, (p.checkLock c).lock = some w → w ≠ [] := by
  simp only [Core.checkLock,Id.run]
  repeat first | exact ok | split | solve | simp

theorem prepare_winner (c : Config) (p : Core) (h : p.eligible ≠ []) :
    ∀ w, outcome (prepare c p).1 = some w → w = p.eligible ∧ w ≠ [] := by
  simp only [prepare]
  split <;> simp [finish,outcome,h]

theorem judge_winner (c : Config) (p : Core) (k : Key) (r : String) (h : p.eligible ≠ []) :
    ∀ w, outcome (judgment c p k r).1 = some w → (w = p.eligible ∨ w = ["J"]) ∧ w ≠ [] := by
  simp only [judgment]
  split
  · simp [finish,outcome]
  · split <;> simp [finish,outcome,h]

theorem ll_calendar_domain {c : Config} (valid : c.Valid) (m : c.m = "LL") :
    (c.calendar.mergeSort (fun a b => a.day <= b.day)).length = 0 ∨ c.names ≠ [] := by
  rw [List.length_mergeSort]
  by_cases e : c.calendar = []
  · exact Or.inl (by simp [e])
  right
  obtain ⟨d,hd⟩ := List.exists_mem_of_ne_nil _ e
  have h := valid.2.2.2.2.2.2.1
  simp only [Config.calendarOK,Bool.and_eq_true,List.all_eq_true] at h
  have ok := h.1.2 d hd
  simp only [Config.correctDay,Bool.and_eq_true] at ok
  obtain ⟨v,hv,hkey⟩ := List.any_eq_true.mp ok.1.2
  have key := beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp hkey).1
  have pre := (List.mem_filter.mp hv).2
  rw [m,key] at pre
  have impossible : ["HSA.E5","HSA.E6","HSA.E7","HSA.E9"].contains d.event ≠ true := by
    intro bad
    simp only [List.contains_iff_mem,List.mem_cons,List.not_mem_nil,or_false] at bad
    rcases bad with eq|eq|eq|eq <;> rw [eq] at pre <;> revert pre <;> decide +kernel
  have actor := ok.2
  rw [if_neg impossible] at actor
  exact List.ne_nil_of_mem (List.contains_iff_mem.mp (Bool.and_eq_true _ _ |>.mp actor).1)

theorem ll_guess_progress (s : State) (valid : s.config.Valid) (m : s.config.m = "LL")
    (pc : s.now.pc = .active) (stack : s.now.stack = [job (.ending .deduction)])
    (who : String) (seat : letterSeat s.now "C" = some who) :
    ∃ l t, step s l = .ok t := by
  have dom := ll_calendar_domain valid m
  have ready : ∃ i, instruction s = .ok i ∧ i ≠ .terminal := by
    simp only [instruction,pc,roundInstruction,stack,job]
    change ∃ i, (endingInstruction s.config {s.now with stack := []} .deduction).map Live.instruction = .ok i ∧ i ≠ .terminal
    have h : letterSeat {s.now with stack := []} "C" = some who := seat
    simp only [endingInstruction,h,dom,not_true_eq_false,dif_neg,not_false_eq_true,Pure.pure,Except.pure,Except.map,Live.power]
    exact ⟨_,rfl,by simp⟩
  obtain ⟨i,hi,ne⟩ := ready
  exact generated_progress s i hi ne

end Forward
