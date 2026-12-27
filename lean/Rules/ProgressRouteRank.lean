import Rules.ProgressStill
import Rules.ProgressFinite

namespace Rule.Progress
open Casting Deal Deal.Evidence Rule.Space Rule.Space.Cost Rule.Space.Safety Machine

def chapter (k : String) : Nat :=
  if k == "轮初任意" then 3 else if k == "分流" then 1 else if k == "答题" then 0 else 2

def turnOrder (k : String) : Nat :=
  if k == "五任意" then 3 else if k == "六友好" then 2 else if k == "九任意" then 1 else 0

def returns (k j : String) :=
  (k == "轮初任意" && j == "轮初附身提交") ||
  (k == "答题" && j == "判定") ||
  ((k == "五任意" || k == "九任意") && j == "任意提交") ||
  ((k == "五任意" || k == "六友好") && (j == "拒绝判定" || j == "御神木提交"))

def exception (k j d : String) :=
  (k == "九任意" && j == "任意提交" && (d == "五任意" || d == "六友好")) ||
  (k == "六友好" && d == "五任意" && openRoom j) ||
  (k == "六友好" && d == "六友好" && j == "七事件")

def ordered (k j d : String) :=
  (k == "分流" && (j == "商议" || j == "手下初区")) ||
  decide (chapter d < chapter k) ||
  (chapter k == 2 && chapter d == 2 &&
    ((k == "换日" && j == "登场") || decide (turnOrder d < turnOrder k))) ||
  (k == d && returns k j)

def checkHop (a : Arc) := match a.dest with
  | .jump j => !stops.contains a.source || (fronts j).all
    (fun d => ordered a.source j d || exception a.source j d)
  | _ => true

def exitPhase (n : Node) (g : E) (d : Target) :=
  (n.key != "九任意" || stableField n "phase") &&
  (n.key != "六友好" ||
    (singleWrite n "phase" Friendly.sixPhase &&
      (match d with
       | .jump "七事件" => sameE g (both Friendly.isEnd (no (f "eventEnd")))
       | _ => true)))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3200000 in
theorem hop_graph : Finale.roundGraph.all checkHop = true ∧ Round.program.nodes.all (fun n =>
    n.effect.exits.all (fun e => exitPhase n e.1 (target e.2))) = true := by decide +kernel

theorem six_move {c first s m l j} (verified : verify Round.program = .ok ())
    (init : Flow.beginGame Round.program Round.extra c = .ok first)
    (reach : Reach Round.program first s) (pc : s.pc = pcAt "六友好")
    (edge : step Round.program s l = .ok m) (dest : m.pc = pcAt j) :
    (m.now.lookup "phase" = some (.key "文本" "7") ∨
     m.now.lookup "phase" = some (.key "文本" "轮末")) ∨
    (j ≠ "七事件" ∧ m.now.lookup "phase" = some (.key "文本" "6")) := by
  obtain ⟨n,env,g,out,e⟩ := transit verified init reach edge
  have key := same_pc (e.pc.symm.trans pc)
  have cert : exitPhase n.node g (target out) = true :=
    List.all_eq_true.mp (List.all_eq_true.mp hop_graph.2 _ e.mem) (g,out) e.entry
  have check := (Bool.and_eq_true_iff.mp cert).2
  simp only [key,bne_self_eq_false,Bool.false_or,Bool.and_eq_true,e.jump dest] at check
  obtain ⟨_,write,actual⟩ := e.write check.1
  rcases or_cond write with ⟨_,changed⟩|⟨notEnded,old⟩
  · rcases or_cond changed with ⟨_,finished⟩|⟨_,proceed⟩
    · rw [txt,E.key,eval.eq_1] at finished
      cases finished
      exact .inl (.inr actual)
    · rw [txt,E.key,eval.eq_1] at proceed
      cases proceed
      exact .inl (.inl actual)
  · have origin := (phase_at e.mem).trans (at_six verified init reach pc)
    rw [field_now origin] at old
    cases old
    refine .inr ⟨?_,actual⟩
    intro eq
    subst j
    have test : sameE g (both Friendly.isEnd (no (f "eventEnd"))) = true := check.2
    have taken := e.guard
    rw [sameE_eq test] at taken
    have endCase := (checked_both taken).1
    rw [notEnded] at endCase
    cases endCase

theorem eligible_hop {c first s m t l k j d} (verified : verify Round.program = .ok ())
    (init : Flow.beginGame Round.program Round.extra c = .ok first)
    (reach : Reach Round.program first s) (src : s.pc = pcAt k) (ks : k ∈ stops)
    (edge : step Round.program s l = .ok m) (mid : m.pc = pcAt j)
    (path : Leg m t) (dest : t.pc = pcAt d) (ds : d ∈ stops) : ordered k j d = true := by
  obtain ⟨n,env,g,out,e⟩ := transit verified init reach edge
  have key := same_pc (e.pc.symm.trans src)
  have cert := List.all_eq_true.mp hop_graph.1 _ e.arc
  simp only [checkHop,e.jump mid,key,List.contains_iff_mem.mpr ks,Bool.not_true,Bool.false_or] at cert
  have later := Reach.extend reach edge
  have reached := path.reachable later
  have shape := List.all_eq_true.mp cert d (path_front verified init later path mid dest ds)
  rcases Bool.or_eq_true_iff.mp shape with ok|bad
  · exact ok
  exfalso
  simp only [exception,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at bad
  rcases bad with (⟨⟨rfl,rfl⟩,either⟩|⟨⟨rfl,rfl⟩,room⟩)|⟨⟨rfl,rfl⟩,rfl⟩
  · have yes : exitPhase n.node g (target out) = true :=
      List.all_eq_true.mp (List.all_eq_true.mp hop_graph.2 _ e.mem) (g,out) e.entry
    have held := (Bool.and_eq_true_iff.mp yes).1
    simp only [key,bne_self_eq_false,Bool.false_or] at held
    have row := (e.unchanged held).trans (at_nine verified init reach src)
    have eq := (leg_fixed verified init later path dest (by simp [either]) mid (by decide)
      "phase" (by decide)).trans row
    rcases either with rfl|rfl
    · rw [at_five verified init reached dest] at eq
      simp at eq
    · rw [at_six verified init reached dest] at eq
      simp at eq
  · have eq := leg_fixed verified init later path dest (by decide) mid room "phase" (by decide)
    rw [at_five verified init reached dest] at eq
    rcases six_move verified init reach src edge mid with (h|h)|⟨_,h⟩ <;> rw [h] at eq <;> simp at eq
  · have eq := leg_fixed verified init later path dest (by decide) mid (by decide) "phase" (by decide)
    rw [at_six verified init reached dest] at eq
    rcases six_move verified init reach src edge mid with (h|h)|⟨ne,_⟩
    · rw [h] at eq; simp at eq
    · rw [h] at eq; simp at eq
    · exact ne rfl

end Rule.Progress
