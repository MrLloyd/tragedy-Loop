import Rules.ProgressAdvance

namespace Rule.Progress
open Casting Deal Deal.Evidence Rule.Space Rule.Space.Cost Rule.Space.Safety Machine

def phaseIn (r : Row) (names : List String) :=
  ∃ k ∈ names, r.lookup "phase" = some (.key "文本" k)

def phaseValues (names : List String) : E → Bool
  | .lit (.key sort k) => sort == "文本" && names.contains k
  | .field .now k => k == "phase"
  | .cond _ a b => phaseValues names a && phaseValues names b
  | _ => false

theorem phase_eval {names lib s env e v}
    (input : phaseIn s.now names) (good : phaseValues names e = true)
    (run : eval lib s env e = .ok v) :
    ∃ k ∈ names, v = .key "文本" k := by
  induction e using phaseValues.induct with
  | case1 sort k =>
    simp only [phaseValues,Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem] at good
    rw [eval.eq_1] at run
    cases run
    exact ⟨k,good.2,by rw [good.1]⟩
  | case2 k =>
    rw [phaseValues,beq_iff_eq] at good
    subst k
    obtain ⟨key,m,h⟩ := input
    change eval lib s env (f "phase") = _ at run
    rw [field_now h] at run
    exact ⟨key,m,(Except.ok.inj run).symm⟩
  | case3 _ _ _ ia ib =>
    rw [phaseValues,Bool.and_eq_true] at good
    rcases or_cond run with ⟨_,q⟩|⟨_,q⟩
    · exact ia good.1 q
    · exact ib good.2 q
  | case4 e _ _ _ => rw [phaseValues] at good <;> first | contradiction | assumption

def early := ["首队长","轮前","手下初区","字母","商议","决战准备","答题","判定"]
def earlyNames := ["开局","商议","决战准备","答题","终局"]
def earlyDest : Target → Bool
  | .jump k => early.contains k
  | .done => true
  | .nested => false

def caption := E.cond Flow.x (txt "决战准备") (txt "复原")
def earlyPhase (n : Node) (g : E) :=
  stableField n "phase" ||
  (sameE g Flow.x && singleWrite n "phase" caption) ||
  (n.effect.pre.isEmpty && n.effect.patch.any fun w =>
     w.1 == "phase" && phaseValues earlyNames w.2)

def earlyControl (n : Node) (g : E) (dest : Target) :=
  !early.contains n.key ||
  (stableField n "loop" &&
    (singleWrite n "day" (.n 1) || (singleWrite n "day" requestDay && sameE g (no Flow.x)) ||
    (earlyDest dest && earlyPhase n g)))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
theorem early_graph : Round.program.nodes.all (fun n =>
    n.effect.exits.all (fun e => earlyControl n e.1 (target e.2))) = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
theorem registered_points : Round.program.nodes.all (fun n =>
    ((Flow.slots ++ Round.pointBudget).map Prod.fst).contains n.point) = true := by decide +kernel

theorem any_view {n : Node} (mem : n ∈ Round.program.nodes) {s} :
    view n.point s = view 0 s :=
  Event.Evidence.same_view (List.contains_iff_mem.mp (List.all_eq_true.mp registered_points _ mem))
    (by unfold Event.Evidence.Registered; decide) _

theorem phase_at {n : Node} (mem : n ∈ Round.program.nodes) {s} :
    (view n.point s).now.lookup "phase" = s.now.lookup "phase" :=
  by rw [any_view mem]; exact window (t := Casting.textT) (by decide +kernel)

variable {s t : State} {l : Label} {n : Normal} {env : Row} {g : E} {out : Machine.Exit}

theorem Transit.keep_phase (e : Transit s t l n env g out) {names}
    (old : phaseIn s.now names) (stable : stableField n.node "phase" = true) :
    phaseIn t.now names := by
  obtain ⟨key,m,h⟩ := old
  exact ⟨key,m,(e.unchanged stable).trans h⟩

theorem Transit.early_phase (e : Transit s t l n env g out)
    (old : phaseIn s.now earlyNames) (safe : earlyPhase n.node g = true) :
    phaseIn t.now earlyNames := by
  simp only [earlyPhase,Bool.or_eq_true,Bool.and_eq_true,List.isEmpty_iff,List.any_eq_true,
    beq_iff_eq] at safe
  rcases safe with (fixed|⟨test,write⟩)|⟨pre,⟨⟨k,x⟩,mem,h,good⟩⟩
  · exact e.keep_phase old fixed
  · obtain ⟨_,value,look⟩ := e.write write
    have hit := e.guard
    rw [sameE_eq test] at hit
    rw [caption,Death.eval_cond hit,if_pos rfl,txt,E.key,eval.eq_1] at value
    cases value
    exact ⟨"决战准备",by decide,look⟩
  · change k = "phase" at h
    subst k
    obtain ⟨_,value,look⟩ := simple_lookup e.run e.bound pre mem
    have before : phaseIn (view n.node.point s).now earlyNames := by
      unfold phaseIn
      rw [phase_at e.mem]
      exact old
    obtain ⟨q,m,rfl⟩ := phase_eval before good value
    exact ⟨q,m,look⟩

end Rule.Progress
