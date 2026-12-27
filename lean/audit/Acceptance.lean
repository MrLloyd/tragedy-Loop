import Lean
import Proof

open Forward

/- 验收命题单独书写，不依赖审核摘要。只有实际的全称定理能交给下列检查。
   不增加公理。缺名只打印缺口，外层 --strict 要求缺口为空。 -/
namespace Acceptance

example (c : Config) (s : State) :
    initializeGame c = .ok s ↔ c.Valid ∧ s = initial c := initialize_iff c s
example (c : Config) (h : c.Valid) :
    ∃ s, initializeGame c = .ok s ∧ Inv s ∧ ∀ t, initializeGame c = .ok t → t = s :=
  initial_unique c h
example (c : Config) (s : State) :
    Reach c s ↔ c.Valid ∧ replay (initial c) (s.log.map Entry.label) = .ok s :=
  reach_replay_iff c s
example (s : State) (l : Forward.Label) :
    (∃ ls, enabled s = .ok ls ∧ l ∈ ls) ↔ ∃ t, step s l = .ok t :=
  allowed_iff s l
example (s u v : State) (l : Forward.Label) (a : step s l = .ok u) (b : step s l = .ok v) :
    u = v ∧ u.log.getLast? = v.log.getLast? := unique_edge a b
example (s : State) (ls : List Forward.Label) (h : enabled s = .ok ls)
    (x y : Forward.Label) (hx : x ∈ ls) (hy : y ∈ ls) : x.mode = y.mode :=
  exclusive s ls h x y hx hy
example (s : State) (w : Seats) (h : outcome s.now = some w) :
    enabled s = .ok [] ∧ ∀ l t, step s l ≠ .ok t := terminal_no_edge s w h
example (s : State) (i n : Nat) :
    successors s i n = (do
      let ls ← enabled s
      ((ls.drop i).take n).mapM (step s)) := successors_exact s i n
example (s : State) (f : Frozen) (rs : List Request) (ms : List Move)
    (hr : f.requests.Perm rs) (hm : f.moves.Perm ms) :
    let a := s.withBatch f
    let b := s.withBatch {f with requests := rs,moves := ms}
    enabled a = enabled b ∧
    ∀ l, step a l = step b l ∧
      ∀ seat n, (step a l).map (observe · seat n) = (step b l).map (observe · seat n) :=
  step_batch_perm s f hr hm
example (s : State) (seat : String) (hi : seat ∈ allSeats) (n : Nat) (hn : n ≤ s.log.length) :
    observe s seat n = some (firstView s.config seat,
      (s.log.take n).flatMap fun e => (e.messages.filter (fun m => seat ∈ m.audience)).map
        fun m => (m.kind,m.args)) := observe_prefix s seat hi n hn
example (s : State) (ls : List Forward.Label) (r : Expansion s ls) (h : expand s ls = .ok r) :
    replay s r.labels = .ok r.state ∧ userLabels r.labels = ls := replay_complete h

example (s : State) : enabled s = .ok [] ↔ ∃ w, outcome s.now = some w :=
  empty_iff_terminal s
example (s : State) (h : outcome s.now = none) :
    (¬ ∃ l t, step s l = .ok t) ↔ ∃ e, instruction s = .error e :=
  deadlock_iff_error s h

example {c : Config} {s : State} (h : Reach c s)
    (pc : s.now.pc = .active) (op : EventOp) (fs : List Frame)
    (stack : s.now.stack = .run (.incident op) :: fs) :
    ∃ l t, step s l = .ok t := reachable_incident_progress h pc op fs stack

example (s : State) (pc : s.now.pc = .active) (f : Frozen) (fs : List Frame)
    (stack : s.now.stack = .submit f :: fs) :
    (∃ l t, step s l = .ok t) ↔ f.index ∉ s.now.used ∧ f.before = s.now.board ∧
      compatible f.moves = true ∧
      ∃ changes, balances s.config s.now.board s.now.limits (bag f.requests) = .ok changes :=
  submit_progress_iff s pc f fs stack

example (s : State) (pc : s.now.pc = .active) (f : Frozen) (fs : List Frame)
    (stack : s.now.stack = .tail f :: fs ∨ s.now.stack = .resumeAt f :: fs ∨
      s.now.stack = .completed f :: fs) : ∃ l t, step s l = .ok t :=
  continuation_progress s pc f fs stack

example {s t : State} (edge : step s .auto = .ok t) (pc : s.now.pc = .active)
    (frame : Frame) (fs : List Frame) (stack : s.now.stack = frame :: fs)
    (kind : ∃ f, frame = .tail f ∨ frame = .resumeAt f ∨
      (frame = .completed f ∧ ∀ x, (Frame.resume false frame).1 ≠ [.run (.post x)])) :
    autoRank t < autoRank s := continuation_descent edge pc frame fs stack kind

def preservation : Prop := ∀ (c : Config) (s : State), Reach c s → Inv s
def progress : Prop := ∀ (c : Config) (s : State), Reach c s → outcome s.now = none →
    ∃ l t, step s l = .ok t
def descent : Prop := ∀ (c : Config) (s t : State), Reach c s → step s .auto = .ok t →
    autoRank t < autoRank s

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  for (decl,signature) in [(`Forward.reachable_inv,``preservation),
                            (`Forward.reachable_progress,``progress),
                            (`Forward.reachable_descent,``descent)] do
    match env.find? decl with
    | none => IO.println s!"missing {decl}"
    | some (.thmInfo thm) =>
      let ok ← liftTermElabM do Meta.isDefEq thm.type (mkConst signature)
      unless ok do throwError "全称命题不匹配 {decl}"
    | _ => throwError "不是定理 {decl}"
end Acceptance
