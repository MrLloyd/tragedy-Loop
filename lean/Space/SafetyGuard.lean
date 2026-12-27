import Space.SafetyPatch

namespace Rule.Space.Safety
open Machine Cost Control

/-- 仅供证明的真值投影。只有所有守卫均已证得布尔型值才可与 filterM 等同。 -/
def yes (v : Result V) : Bool :=
  match v with
  | .ok (.b true) => true
  | _ => false

private theorem filter_loop {α : Type} {f : α → Result V} {xs : List α}
    (typed : ∀ x ∈ xs, Returns (f x) .bit) (acc : List α) :
    List.filterAuxM (fun x => do truth (← f x)) xs acc =
      .ok ((xs.filter (fun x => yes (f x))).reverse ++ acc) := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨v,hit,ok⟩ := typed x (by simp)
    obtain ⟨b,rfl⟩ := typed_bit ok
    have tail := ih (fun y hy => typed y (by simp [hy]))
    rw [List.filterAuxM,List.filter_cons,hit]
    cases b
    · exact tail acc
    · rw [if_pos (show yes (.ok (.b true)) = true from rfl),List.reverse_cons,List.append_assoc]
      exact tail (x::acc)

theorem guard_filter {α : Type} {f : α → Result V} {xs : List α}
    (typed : ∀ x ∈ xs, Returns (f x) .bit) :
    xs.filterM (fun x => do truth (← f x)) = .ok (xs.filter (fun x => yes (f x))) := by
  rw [List.filterM,filter_loop typed []]
  simp [Bind.bind,Except.bind,Pure.pure,Except.pure]

def guards (p : Program) (s : State) (f : Frame) :=
  (p.nodes.filter (·.key == f.address)).filter fun node =>
    yes (eval p.library (restrict p.schema node.point (snapshot s)) f.env node.guard)

def exits (p : Program) (s : State) (n : Node) (env : Row) :=
  n.effect.exits.filter fun e => yes (eval p.library (restrict p.schema n.point (snapshot s)) env e.1)

theorem guard_matches {p s} (verified : verify p = .ok ())
    (full : Complete p.schema (snapshot s)) (f : Frame) :
    (p.nodes.filter (·.key == f.address)).filterM (fun node => do
      truth (← eval p.library (restrict p.schema node.point (snapshot s)) f.env node.guard)) =
      .ok (guards p s f) := by
  apply guard_filter (f := fun (node : Node) =>
    eval p.library (restrict p.schema node.point (snapshot s)) f.env node.guard)
  intro node hit
  obtain ⟨_,check⟩ := verify_checked verified (List.mem_filter.mp hit).1
  exact checked_eval check full (vacuous _) check.guard

theorem exit_matches {p s n layout env} (checked : Checked p n layout)
    (full : Complete p.schema (snapshot s)) (fit : Fits env layout) :
    n.effect.exits.filterM (fun e => do
      truth (← eval p.library (restrict p.schema n.point (snapshot s)) env e.1)) =
      .ok (exits p s n env) := by
  apply guard_filter (f := fun (e : E × Machine.Exit) =>
    eval p.library (restrict p.schema n.point (snapshot s)) env e.1)
  rintro ⟨g,out⟩ mem
  exact checked_eval checked full fit (checked.exits.2 g out mem).1

def CanLeave (p : Program) (s : State) (n : Node) (env : Row) (tail : List Work) :
    Machine.Exit → Prop
  | .push _ => True
  | .pop => tail ≠ []
  | .ret _ => ∃ normal cut rest, tail = .resume normal cut :: rest
  | .endGame winners =>
    eval p.library (restrict p.schema n.point (snapshot s)) env winners ≠
      .ok (.many .seq seatT [])

theorem transfer_total {p s n env tail out layout} (checked : Checked p n layout)
    (full : Complete p.schema (snapshot s)) (fit : Fits env layout)
    (valid : CheckedExit p n layout out) (can : CanLeave p s n env tail out) :
    ∃ pc, Machine.transfer p.library (restrict p.schema n.point (snapshot s)) env tail out =
      .ok pc := by
  cases out with
  | push b =>
    obtain ⟨w,ws,ok⟩ := enter_total b tail
    exact ⟨_,ok⟩
  | pop =>
    obtain ⟨w,ws,rfl⟩ := List.ne_nil_iff_exists_cons.mp can
    exact ⟨.live w ws,rfl⟩
  | ret cut =>
    obtain ⟨a,b,rest,rfl⟩ := can
    obtain ⟨v,e,t⟩ := checked_eval checked full fit
      (show expect p n layout "中断" cut .bit = .ok () from valid)
    obtain ⟨x,rfl⟩ := typed_bit t
    exact ⟨.live (.run (resume x a b)) rest,by rw [Machine.transfer,e]; rfl⟩
  | endGame winners =>
    obtain ⟨v,e,t⟩ := checked_eval checked full fit
      (show expect p n layout "胜者" winners groupT = .ok () from valid)
    obtain ⟨xs,rfl,good⟩ := typed_many t
    cases xs with
    | nil => exact False.elim (can e)
    | cons x xs =>
      obtain ⟨k,rfl⟩ := typed_key (good x (by simp))
      have rest : Elements xs seatT := fun v h => good v (by simp [h])
      obtain ⟨ks,more⟩ := decode_keys (valid_seq rest)
      refine ⟨.finish k ks,?_⟩
      simp only [Machine.transfer,e,seats,seatT,Machine.keys,bne_self_eq_false,
        Bool.false_eq_true,if_false,pure_bind,List.mapM_cons,beq_self_eq_true,if_true,
        Bind.bind,Except.bind,Pure.pure,Except.pure] at more ⊢
      rw [more]
      rfl

end Rule.Space.Safety
