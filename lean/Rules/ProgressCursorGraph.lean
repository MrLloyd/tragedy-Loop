import Rules.ProgressWinner
namespace Rule.Progress
open Casting Deal Deal.Evidence Rule.Space Rule.Space.Cost Rule.Space.Safety Machine
open Friendly.Evidence.Phase (win)

def liveNames := ["开局","商议","复原","轮初","1","2","3","4","5","6","7","8","9",
  "轮末","决战准备","答题","C推理"]

structure Choice where
  won : E
  other : E
  inverted : Bool := false

def Choice.phase (choice : Choice) :=
  if choice.inverted then
    E.cond (no (empty choice.won)) (txt "终局") choice.other
  else E.cond (empty choice.won) choice.other (txt "终局")

def charts : List Choice :=
  [⟨Flow.skip,txt "答题",false⟩,⟨Flow.judged,txt "答题",false⟩,⟨Flow.deduction,txt "决战准备",false⟩,
   ⟨Round.winNow,.cond Round.isNext (txt "商议")
    (.cond Round.cReasoning (txt "C推理") (txt "决战准备")),true⟩,
   ⟨win,.cond Stock.anyDemand (txt "轮末") (f "phase"),false⟩]

def columns (n : Node) := n.effect.pre.all (fun w => w.1 == "finaleRecords")
def withPre (n : Node) (q : Choice) :=
  n.effect.pre.isEmpty || (sameE q.won win && columns n)

def chartPhase (n : Node) (q : Choice) :=
  withPre n q && phaseValues liveNames q.other && Agree.containsWrite n.effect.patch "phase" q.phase

def recordWinner (n : Node) (w : E) :=
  Agree.containsWrite n.effect.patch "winners" w ||
    (stableField n "winners" && (plainKeys.contains n.key || sameE w Round.winNow))

def showEnd (n : Node) (g w : E) :=
  charts.any fun q => sameE w q.won && condition (no (empty q.won)) g &&
    chartPhase n q && recordWinner n q.won

def showLive (n : Node) (g : E) :=
  stableField n "phase" || Event.Evidence.preReset n "phase" (.key "文本" "轮初") ||
  (columns n && n.effect.patch.any (fun p => p.1 == "phase" && phaseValues liveNames p.2)) ||
  charts.any (fun q => condition (empty q.won) g && chartPhase n q)

def checkCursor (n : Node) (g : E) : Machine.Exit → Bool
  | .endGame w => showEnd n g w
  | .push (.unit ⟨_,[]⟩) => showLive n g
  | _ => false

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
theorem cursor_graph : Round.program.nodes.all (fun n =>
    n.effect.exits.all (fun e => checkCursor n e.1 e.2)) = true := by decide +kernel

theorem chart_break {lib snap env v b} {q : Choice}
    (guard : eval lib snap env (empty q.won) = .ok (.b b))
    (run : eval lib snap env q.phase = .ok v) :
    eval lib snap env (if b then q.other else txt "终局") = .ok v := by
  have dual := Event.Evidence.flip_exact (b := no (empty q.won)) (.inr rfl) guard
  unfold Choice.phase at run
  cases eq : q.inverted <;> rw [eq] at run <;>
    cases b <;> simpa only [if_true,Bool.false_eq_true,if_false,Death.eval_cond guard,
      Death.eval_cond dual,Bool.not_true,Bool.not_false] using run

def Compatible (n : Node) (s : State) (mid : Snapshot) :=
  ∀ k, k ≠ "finaleRecords" → mid.now.lookup k = (view n.point s).now.lookup k

theorem commit_observation {s t n l env k x}
    (exec : execute Round.program s n l = .ok t)
    (bind : bindValues n.binding l.values = .ok env)
    (pre : columns n.node = true)
    (write : (k,x) ∈ n.node.effect.patch) :
    ∃ mid v, eval Round.program.library mid (env ++ n.env) x = .ok v ∧
      t.now.lookup k = some v ∧ Compatible n.node s mid ∧
      (n.node.effect.pre = [] → mid = view n.node.point s) := by
  obtain ⟨before,tmp,v,e,h,term,actual⟩ := commit_lookup exec bind write
  refine ⟨_,_,term,actual,?_,?_⟩
  · intro key ne
    apply Friendly.Evidence.Phase.lifted
    apply (install_frame h).2.2 key
    left
    rw [writes_names (p := Round.program) (n := n.node) (s := snapshot s) (env := env ++ n.env) e]
    intro member
    obtain ⟨a,m,rfl⟩ := List.mem_map.mp member
    exact ne (beq_iff_eq.mp (List.all_eq_true.mp pre _ m))
  · intro noPre
    rw [noPre] at e
    cases e
    cases h
    rfl

theorem pre_ok {n q} (ok : withPre n q = true) : columns n = true := by
  rcases Bool.or_eq_true_iff.mp ok with a|b
  · rw [columns,List.isEmpty_iff.mp a]; rfl
  · exact (Bool.and_eq_true_iff.mp b).2

theorem reliable {n s q mid} (ok : withPre n q = true)
    (agree : Compatible n s mid) (all : n.effect.pre = [] → mid = view n.point s)
    (env : Row) : eval Round.program.library mid env q.won =
      eval Round.program.library (view n.point s) env q.won := by
  rcases Bool.or_eq_true_iff.mp ok with a|b
  · rw [all (List.isEmpty_iff.mp a)]
  · rw [sameE_eq (Bool.and_eq_true_iff.mp b).1]
    exact frame_read _ agree

end Rule.Progress
