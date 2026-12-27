import Proof.Descent
import Proof.Frames
namespace Forward

private theorem no_mortal (c : Config) (b : Board) (a : String) :
    mortalHits c b a 0 = 0 := by simp [mortalHits]

theorem no_death_without_request (c : Config) (b : Board) (l : Limits) (rs : List Request)
    (no : rs.any (fun r => match r.effect with | .kill _ => true | _ => false) = false) :
    deaths c b l (bag rs) = [] := by
  have zero (a : String) : bag rs (.kill a) = 0 := by
    induction rs with
    | nil => rfl
    | cons r rs ih =>
      simp only [List.any_cons,Bool.or_eq_false_iff] at no
      have different : r.effect ≠ .kill a := by
        intro h
        have k := no.1
        rw [h] at k
        contradiction
      specialize ih no.2
      simp [bag] at ih
      simp [bag,different,ih]
  have none (xs : List String) :
      (xs.map fun t => mortalHits c b t (bag rs (.kill t)) - b.count t "护").sum = 0 := by
    induction xs <;> simp_all [no_mortal]
  simp only [deaths,hits,none]
  simp [zero,no_mortal]

theorem executed_kill_requires_request {c : Config} {b : Board} {l : Limits} {used : List Nat}
    {f : Frozen} {xs : List Applied} (run : Frame.execute c b l used (.submit f) = .ok xs)
    {ap : Applied} (member : ap ∈ xs) (killed : ap.result.killed ≠ []) :
    f.requests.any (fun r => match r.effect with | .kill _ => true | _ => false) = true := by
  simp only [Frame.execute] at run
  split at run
  · cases run
  split at run
  · cases run
  cases eq : balances c b l (bag f.requests) with
  | error => simp [commit,settle,eq,Bind.bind,Except.bind,Pure.pure,Except.pure] at run
  | ok cells =>
    simp [commit,settle,eq,Bind.bind,Except.bind,Except.pure,Pure.pure] at run
    subst xs
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp member
    rw [← Bool.not_eq_false]
    intro bad
    exact killed (no_death_without_request c b l _ bad)

theorem due_exhausted (t : Timing) (xs : List Delayed) :
    (takeDue t xs).2.any (·.due == t) = false := by
  simp only [List.any_eq_false,beq_iff_eq]
  exact due_removed t xs

theorem due_present (t : Timing) (xs : List Delayed)
    (h : (takeDue t xs).1 ≠ []) : xs.any (·.due == t) = true := by
  obtain ⟨j,hj⟩ := List.exists_mem_of_ne_nil _ h
  obtain ⟨d,hd,_⟩ := List.mem_map.mp hj
  exact List.any_eq_true.mpr ⟨d,List.mem_filter.mp hd⟩

theorem due_descent (s : State) (pc : s.now.pc = .active)
    (phase : s.now.phase = "9") (fs : List Frame)
    (stack : s.now.stack = job (.action .exitStep) :: fs)
    (front : fs.any (· == job (.phase .dusk)) = false)
    (due : (takeDue ⟨s.now.loop,s.now.day,"日末"⟩ s.now.tasks).1 ≠ []) :
    ∃ t, step s .auto = .ok t ∧ autoRank t < autoRank s := by
  let time := Timing.mk s.now.loop s.now.day "日末"
  let ds := takeDue time s.now.tasks
  let rs := ds.1.filterMap fun j => if j.name == "主死" then some (loss j.name) else none
  let p := {s.now with stack := fs,tasks := ds.2}
  let q := (p.push [job (.action .exitStep)]).batch s.log.length "到期" rs
  have ins : instruction s = .ok (.auto fun _ => (q,[])) := by
    simp only [instruction,pc]
    simp only [roundInstruction,stack,job]
    change (actionInstruction s {s.now with stack := fs} .exitStep).map Live.instruction = _
    simp only [actionInstruction,phase,beq_self_eq_true,if_true,List.isEmpty_iff, Bool.not_eq_true']
    rw [if_pos (by simpa using due)]
    simp only [q,p,phase,ds,time,rs]
    rfl
  have harmless : rs.any (fun r => match r.effect with | .kill _ => true | _ => false) = false := by
    apply List.any_eq_false.mpr
    intro r hr
    obtain ⟨j,_,hj⟩ := List.mem_filterMap.mp hr
    split at hj <;> cases hj
    exact Bool.false_ne_true
  simp only [step,ins,Bind.bind,Except.bind,Instruction.apply?,Pure.pure,Except.pure,
    Except.ok.injEq,exists_eq_left']
  have exhausted := due_exhausted time s.now.tasks
  have present := due_present time s.now.tasks due
  have ne : (job (.action .exitStep) == job (.phase .dusk)) = false := by decide
  have subne (f : Frozen) : (Frame.submit f == job (.phase .dusk)) = false := by rfl
  unfold time at exhausted present ds
  simp only [autoRank,appendEdge,q,p,stack,Core.batch,Core.push,List.singleton_append,List.map_cons,
    List.sum_cons,pc,phase,List.any_cons,subne,ne,front,ds,exhausted,present,beq_self_eq_true]
  simp only [Frame.weight,harmless]
  simp [Frozen.pending,job,Program.weight] at harmless ⊢
  rw [if_neg (by
    rintro ⟨r,hr,h⟩
    exact Bool.false_ne_true ((harmless r hr).symm.trans h))]
  rw [if_neg (by
    rintro ⟨d,hd,h⟩
    exact due_removed time s.now.tasks d hd h)]
  omega

end Forward
