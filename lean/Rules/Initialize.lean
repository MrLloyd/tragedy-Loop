import Rules.Certificate
namespace Rule.Invariant
open Machine Space.Safety Space.Cost

def prepared (r : Row) : Snapshot :=
  let base := r ++ Flow.seed ++ Round.extra
  ⟨base,base,[],[]⟩

def openBook (p : Program) : Book := ⟨p.schema,0,p.library⟩

def initialOK (p : Program) (w : Write) :=
  let t := infer p.schema 0 p.library [] w.root (Casting.expr w.root)
  accepted (writeCheck (openBook p) w) && t.toOption.isSome &&
    t.toOption == allow p.schema 0 w.field

def prepare (p : Program) (s : Snapshot) (ws : List Write) :=
  ws.mapM fun w => do
    writeCheck (openBook p) w
    let val ← eval p.library (restrict p.schema 0 s) [] (Casting.expr w.root)
    return (w.field,val)

theorem prepare_total {p : Program} {s : Snapshot} (closed : Closed p.schema 0 p.library)
    (full : Complete p.schema s) (ws : List Write)
    (distinct : (ws.map Write.field).Nodup) (pass : ws.all (initialOK p) = true) :
    ∃ xs, prepare p s ws = .ok xs ∧ xs.map Prod.fst = ws.map Write.field ∧
      Installable p.schema 0 xs := by
  induction ws with
  | nil => exact ⟨[],rfl,rfl,by simp [Installable]⟩
  | cons w ws ih =>
    rw [List.all_cons,Bool.and_eq_true] at pass
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp distinct
    obtain ⟨next,ok,keys,can⟩ := ih rest pass.2
    have h := pass.1
    simp only [initialOK,Bool.and_eq_true,accepted_iff,beq_iff_eq] at h
    cases result : infer p.schema 0 p.library [] w.root (Casting.expr w.root) with
    | error msg => simp [result,Except.toOption] at h
    | ok t =>
      obtain ⟨v,ev,ty⟩ := eval_total (complete_reads full 0) closed (vacuous []) result
      rw [result] at h
      refine ⟨(w.field,v)::next,?_,by simp [keys],by simpa [keys] using distinct,?_⟩
      · unfold prepare at ok ⊢
        rw [List.mapM_cons,ok]
        simp only [h.1.1,ev,Bind.bind,Except.bind,Pure.pure,Except.pure]
      · intro k u member
        rcases List.mem_cons.mp member with eq|mem
        · cases eq
          exact ⟨by rw [ty.1]; exact h.2.symm,ty.2⟩
        · exact can.2 _ _ mem

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 18000 in
theorem initial_roots : Deal.initialWrites.all (initialOK Round.program) = true := by decide +kernel

theorem init_equation {p c r} (legal : Casting.parse c = .ok r) :
    Flow.beginGame p Round.extra c = (prepare p (prepared r) Deal.initialWrites >>= fun vs =>
     install p.schema 0 (prepared r) vs >>= fun t => pure (⟨t.now,pcAt "首队长",[]⟩ : State)) := by
  unfold Flow.beginGame
  rw [legal]
  rfl

theorem start_total (closed : Closed Round.program.schema 0 Round.program.library)
    {c r} (legal : Casting.parse c = .ok r) :
    ∃ first, Flow.beginGame Round.program Round.extra c = .ok first ∧
    Complete Round.program.schema (snapshot first) ∧ first.pc = pcAt "首队长" ∧ first.log = [] := by
  have cov := prepared_covers ((Casting.legal_iff c r).mp legal).2.1
  have full : Complete Round.program.schema (prepared r) := ⟨cov,cov,by simp [prepared]⟩
  obtain ⟨xs,run,_,ok⟩ := prepare_total closed full Deal.initialWrites (by decide) initial_roots
  obtain ⟨u,edge,hu⟩ := install_total full ok
  refine ⟨⟨u.now,pcAt "首队长",[]⟩,?_,⟨hu.1,hu.1,by simp [snapshot]⟩,rfl,rfl⟩
  rw [init_equation legal,run]
  simp only [edge,Bind.bind,Except.bind,Pure.pure,Except.pure]

theorem start_iff (closed : Closed Round.program.schema 0 Round.program.library) (c) :
    (∃ first, Flow.beginGame Round.program Round.extra c = .ok first) ↔
      ∃ r, Casting.decode c = .ok r ∧ Casting.Valid r := by
  constructor
  · rintro ⟨first,h⟩
    unfold Flow.beginGame at h
    obtain ⟨r,legal,_⟩ := ok_bind h
    exact ⟨r,(Casting.legal_iff c r).mp legal⟩
  · rintro ⟨r,h⟩
    obtain ⟨first,ok,_⟩ := start_total closed ((Casting.legal_iff c r).mpr h)
    exact ⟨first,ok⟩

end Rule.Invariant
