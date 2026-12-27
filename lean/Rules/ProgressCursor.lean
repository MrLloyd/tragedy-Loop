import Rules.ProgressCursorGraph
import Rules.Progress
namespace Rule.Progress
open Casting Deal Deal.Evidence Rule.Space Rule.Space.Cost Rule.Space.Safety Machine

def EndState (s : State) (a : String) (rest : List String) :=
  s.now.lookup "phase" = some (V.key "文本" "终局") ∧
    (Invariant.items s.now "winners" ≠ [] →
      Invariant.items s.now "winners" = (a::rest).map (V.key "席"))

def Closed (s : State) := match s.pc with
  | .finish w ws => EndState s w ws
  | .live .. => phaseIn s.now liveNames

theorem prepare_chart {s t n l env q}
    (exec : execute Round.program s n l = .ok t)
    (bind : bindValues n.binding l.values = .ok env)
    (cert : chartPhase n.node q = true) {b}
    (test : eval Round.program.library (view n.node.point s) (env ++ n.env)
      (empty q.won) = .ok (.b b)) :
    ∃ mid v, eval Round.program.library mid (env ++ n.env)
      (if b then q.other else txt "终局") = .ok v ∧ t.now.lookup "phase" = some v ∧
      Compatible n.node s mid := by
  simp only [chartPhase,Bool.and_eq_true] at cert
  obtain ⟨⟨pre,_⟩,write⟩ := cert
  obtain ⟨mid,v,ev,look,frame,id⟩ := commit_observation exec bind (pre_ok pre)
    (Agree.containsWrite_mem write)
  have guard : eval Round.program.library mid (env ++ n.env) (empty q.won) = .ok (.b b) := by
    simp only [empty,E.eq,E.size,E.n,eval.eq_1,eval.eq_4,eval.eq_5,reliable pre frame id] at test ⊢
    exact test
  exact ⟨_,_,chart_break guard ev,look,frame⟩

variable {s t : State} {l : Label} {n : Normal} {env : Row} {g : E} {out : Machine.Exit}

theorem Transit.sign (e : Transit s t l n env g out) : checkCursor n.node g out = true :=
  List.all_eq_true.mp (List.all_eq_true.mp cursor_graph _ e.mem) (g,out) e.entry

theorem Transit.phase_value (e : Transit s t l n env g out) {mid x v}
    (input : phaseIn s.now liveNames)
    (run : eval Round.program.library mid (env ++ n.env) x = .ok v)
    (look : t.now.lookup "phase" = some v) (frame : Compatible n.node s mid)
    (safe : phaseValues liveNames x = true) : phaseIn t.now liveNames := by
  have previous : phaseIn mid.now liveNames := by
    unfold phaseIn
    rw [frame "phase" (by decide),phase_at e.mem]
    exact input
  obtain ⟨key,m,rfl⟩ := phase_eval previous safe run
  exact ⟨key,m,look⟩

theorem Transit.phase_live (e : Transit s t l n env g out) (old : phaseIn s.now liveNames)
    (cert : showLive n.node g = true) : phaseIn t.now liveNames := by
  simp only [showLive,Bool.or_eq_true,Bool.and_eq_true,List.any_eq_true,beq_iff_eq] at cert
  rcases cert with ((fixed|reset)|⟨pre,⟨⟨key,x⟩,m,eq,ok⟩⟩)|⟨q,_,guard,chart⟩
  · exact e.keep_phase old fixed
  · exact ⟨"轮初",by decide,Event.Evidence.cleared e.run reset⟩
  · change key = "phase" at eq
    subst key
    obtain ⟨_,_,term,look,agree,_⟩ := commit_observation e.run e.bound pre m
    exact e.phase_value old term look agree ok
  · obtain ⟨_,_,term,look,agree⟩ := prepare_chart e.run e.bound chart (condition_eval guard e.guard)
    have safe := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp chart).1).2
    exact e.phase_value old (x := q.other) term look agree safe

theorem Transit.phase_done {w} (e : Transit s t l n env g (.endGame w))
    (before : NoWinner s) : Closed t := by
  obtain ⟨a,rest,pc,won⟩ := ending e.land
  have ok : showEnd n.node g w = true := e.sign
  simp only [showEnd,List.any_eq_true,Bool.and_eq_true] at ok
  obtain ⟨q,_,⟨⟨same,guard⟩,chart⟩,winner⟩ := ok
  rw [sameE_eq same] at won
  have nonempty := Event.Evidence.flip_exact (b := empty q.won) (.inl rfl) (condition_eval guard e.guard)
  obtain ⟨_,_,ev,look,_⟩ := prepare_chart e.run e.bound chart nonempty
  simp [txt,E.key,eval.eq_1,Pure.pure,Except.pure] at ev
  cases ev
  unfold Closed
  rw [pc]
  refine ⟨look,?_⟩
  intro someWinners
  rcases Bool.or_eq_true_iff.mp winner with written|retained
  · have pre := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp chart).1).1
    obtain ⟨_,_,val,record,frame,id⟩ := commit_observation e.run e.bound (pre_ok pre)
      (Agree.containsWrite_mem written)
    rw [reliable pre frame id,won] at val
    cases val
    simp [Invariant.items,record]
  · obtain ⟨fixed,either⟩ := Bool.and_eq_true_iff.mp retained
    have prior : Invariant.items s.now "winners" ≠ [] := by
      simpa only [Invariant.items,e.unchanged fixed] using someWinners
    rcases Bool.or_eq_true_iff.mp either with key|route
    · exact False.elim (prior (before _ e.pc (List.contains_iff_mem.mp key)))
    · rw [sameE_eq route] at won
      have available : Invariant.items (view n.node.point s).now "winners" ≠ [] := by
        simpa only [Invariant.items,winner_at e.mem] using prior
      have h := win_when_set available won
      rw [winner_at e.mem] at h
      simp [Invariant.items,e.unchanged fixed,h]

theorem Transit.close (e : Transit s t l n env g out)
    (before : NoWinner s) (old : Closed s) : Closed t := by
  unfold Closed at old
  rw [e.pc] at old
  have proof := e.sign
  match out with
  | .endGame _ => exact e.phase_done before
  | .push (.unit ⟨k,[]⟩) =>
    unfold Closed
    rw [e.link (k := k) rfl]
    exact e.phase_live old proof
  | .push (.unit ⟨_,_::_⟩) | .push (.batch ..) | .push (.thenDo ..) |
    .push (.invoke ..) | .pop | .ret _ => contradiction

theorem reached_closed {c first s} (verified : verify Round.program = .ok ())
    (init : Flow.beginGame Round.program Round.extra c = .ok first)
    (reach : Reach Round.program first s) : Closed s := by
  induction reach with
  | initial =>
    unfold Closed
    rw [(Finale.initial_control init).2]
    exact ⟨"开局",by decide,Event.Evidence.initial_field init (by decide) (by decide +kernel) rfl⟩
  | extend prior edge old =>
    obtain ⟨_,_,_,_,e⟩ := transit verified init prior edge
    exact e.close (no_winner verified init prior) old

theorem cursor_H {c first s} (verified : verify Round.program = .ok ())
    (init : Flow.beginGame Round.program Round.extra c = .ok first)
    (reach : Reach Round.program first s) : Invariant.CursorValid Round.program s := by
  have closed := reached_closed verified init reach
  unfold Closed at closed
  unfold Invariant.CursorValid
  rcases (Finale.round_prefix init reach).2 with ⟨key,pc⟩|⟨_,_,done⟩
  · rw [pc] at closed ⊢
    obtain ⟨name,m,h⟩ := closed
    have live : outcome s = none := by rw [outcome,pc]; rfl
    obtain ⟨_,_,_,location,guard,_⟩ := (all_modes verified init reach live).2.1
    rw [pc] at location
    cases location
    obtain ⟨k,n,_⟩ := active_node guard
    constructor
    · rw [h]
      intro last
      have same := (V.key.inj (Option.some.inj last)).2
      exact (by decide : "终局" ∉ liveNames) (same ▸ m)
    · intro w hw f hf
      obtain rfl := List.mem_singleton.mp hw
      obtain rfl := List.mem_singleton.mp hf
      exact List.mem_map.mpr ⟨_,n,k⟩
  · rw [done] at closed ⊢
    exact closed

end Rule.Progress
