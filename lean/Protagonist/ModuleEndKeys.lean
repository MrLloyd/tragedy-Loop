import Protagonist.ModuleRoundSeats
import Protagonist.ModulePhaseSection
import Protagonist.ModuleTagPoint

/-! 轮末展示段内的可达来源。揭示和失败均不能与换相同一步；
    在轮末控制区，唯一能发出它们的是 80，之后没有回到 80 的弧。 -/
namespace Joint.ModuleSupport.Delta
open Rule Machine Rule.Progress Rule.Space.Cost Rule.Space.Safety Origin
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

def EndReport (r : Read) : Prop := r.kind = "揭示" ∨ r.kind = "失败"

def permittedEnd (n : Node) := Tagged.allowed n.point "揭示" || Tagged.allowed n.point "失败"
def endArc (n : Node) : Rule.Space.Cost.Target → Bool
  | .jump k => (!endingKeys.contains n.key || k != "轮末") &&
    (!["奖励","快照","分流"].contains k || stableField n "phase")
  | _ => true

def properEnd (n : Node) :=
  (!permittedEnd n || stableField n "phase") &&
  (!endingKeys.contains n.key || !permittedEnd n || n.key == "轮末") &&
  (n.key != "轮末" || (n.point == 80 && stableField n "phase" &&
    n.effect.pre.isEmpty && sameE n.effect.messages Round.finalMessages)) &&
  n.effect.exits.all (fun pair => endArc n (target pair.2))

theorem end_nodes : Round.program.nodes.all properEnd = true := by decide +kernel

variable {j : Lean.Json} {a : String} {root s t u : State}
  {xs ys : List Read} {r : Read} {n : Normal}

theorem Hop.used (h : Hop a s t xs)
    (init : Flow.beginGame Round.program Round.extra j = .ok root)
    (reach : Reach Round.program root s) :
    ∃ l n env g out ms, Transit s t l n env g out ∧ normalize Round.program s = .ok (some n) ∧
      l ∈ n.labels ∧ EffectSupport.published s n l.values = .ok ms ∧ xs = slice s a ms := by
  obtain ⟨n,l,ms,norm,lab,ran,sent,eq⟩ := h.ran
  have edge := edge_iff.mpr (show ∃ m, normalize Round.program s = .ok (some m) ∧
      l ∈ m.labels ∧ execute Round.program s m l = .ok t from ⟨n,norm,lab,ran⟩)
  rcases (Finale.round_prefix init reach).2 with ⟨k,pc⟩|⟨_,_,done⟩
  · obtain ⟨gs,_,tail,_⟩ := resolve_necessary Invariant.installed_verify
      (Invariant.reachable_layout init reach).1 (normalized_at pc norm)
    obtain ⟨name,member,active⟩ := active_node gs
    obtain ⟨env',g',out',bound,mem,hit,land⟩ := Agree.taken_exit ran
    rw [tail] at land
    exact ⟨_,_,_,_,_,_,⟨by rw [name]; exact pc,member,yes_eval active,edge,ran,bound,mem,hit,land⟩,
      norm,lab,sent,eq⟩
  · simp [normalize,done] at norm

theorem panel_phase (init : Flow.beginGame Round.program Round.extra j = .ok root)
    (reach : Reach Round.program root s) (seat : a ∈ who) (safe : Intact root) :
    s.now.lookup "phase" = some (.key "文本" (Received s a).phase) :=
  (received_time init (Finale.initial_control init).1 reach seat safe).2.2

theorem Hop.distinct (h : Hop a s t xs)
    (init : Flow.beginGame Round.program Round.extra j = .ok root)
    (reach : Reach Round.program root s) (safe : Intact root)
    (mem : r ∈ xs) (ch : r.changed = true) : t.now.lookup "phase" ≠ s.now.lookup "phase" := by
  obtain ⟨seat,seen⟩ := h.panel init reach safe mem (h.changed mem ch)
  obtain ⟨_,edge⟩ := h.real
  intro same
  rw [panel_phase init (.extend reach edge) seat safe,panel_phase init reach seat safe] at same
  simp [Read.changed,seen.before,seen.after,(V.key.inj (Option.some.inj same)).2] at ch

theorem Hop.report (h : Hop a s t xs)
    (init : Flow.beginGame Round.program Round.extra j = .ok root)
    (reach : Reach Round.program root s)
    (mem : r ∈ xs) (kind : EndReport r) :
    t.now.lookup "phase" = s.now.lookup "phase" ∧
    (s.now.lookup "phase" = some (.key "文本" "轮末") → s.pc = pcAt "轮末") := by
  obtain ⟨l,n,_,_,_,ms,e,norm,legal,sent,rfl⟩ := h.used init reach
  obtain ⟨_,_,_,_,_,_,step⟩ := from_step init reach norm legal sent
  have considered : Action.relevant r.msg = true := by
    rcases kind with k|k <;> unfold Read.kind at k <;> rw [Action.relevant,k] <;> rfl
  have report := (Tagged.receipt init reach step mem considered).1
  have allowed : permittedEnd n.node = true := by
    unfold permittedEnd
    rcases kind with k|k <;> rw [k] at report <;> simp [report]
  have ok := List.all_eq_true.mp end_nodes _ e.mem
  simp only [properEnd,Bool.and_eq_true,Bool.or_eq_true,allowed,Bool.not_true,
    Bool.false_eq_true,false_or,or_false] at ok
  refine ⟨e.unchanged ok.1.1.1,?_⟩
  intro phase
  have inside := List.contains_iff_mem.mpr (phase_end init reach phase e.pc)
  have key : n.node.key = "轮末" := by simpa only [inside,Bool.not_true,Bool.false_eq_true,false_or,beq_iff_eq] using ok.1.1.2
  exact e.pc.trans (congrArg pcAt key)

theorem Hop.entering (h : Hop a s t xs)
    (init : Flow.beginGame Round.program Round.extra j = .ok root)
    (reach : Reach Round.program root s)
    (changed : t.now.lookup "phase" ≠ s.now.lookup "phase")
    (last : t.now.lookup "phase" = some (.key "文本" "轮末"))
    {k} (pc : t.pc = pcAt k) : t.pc = pcAt "轮末" := by
  obtain ⟨l,n,env,g,out,_,e,_⟩ := h.used init reach
  have step := phase_end init (.extend reach e.raw) last pc
  rcases List.mem_cons.mp step with rfl|later
  · exact pc
  have cert := List.all_eq_true.mp end_nodes _ e.mem
  have good := List.all_eq_true.mp (Bool.and_eq_true_iff.mp cert).2 (g,out) e.entry
  dsimp only at good
  rw [e.jump pc,endArc] at good
  have near := List.contains_iff_mem.mpr later
  have stable : stableField n.node "phase" = true := by
    simpa only [near,Bool.not_true,Bool.false_or] using (Bool.and_eq_true_iff.mp good).2
  exact False.elim (changed (e.unchanged stable))

theorem Hop.no_back (h : Hop a s t xs)
    (init : Flow.beginGame Round.program Round.extra j = .ok root)
    (reach : Reach Round.program root s)
    (atEnd : s.now.lookup "phase" = some (.key "文本" "轮末")) :
    t.pc ≠ pcAt "轮末" := by
  intro pc
  obtain ⟨l,n,env,g,out,_,e,_⟩ := h.used init reach
  have cert := List.all_eq_true.mp end_nodes _ e.mem
  have good := List.all_eq_true.mp (Bool.and_eq_true_iff.mp cert).2 (g,out) e.entry
  dsimp only at good
  rw [e.jump pc,endArc] at good
  have now := List.contains_iff_mem.mpr (phase_end init reach atEnd e.pc)
  simp at good
  exact good (List.contains_iff_mem.mp now)

end Joint.ModuleSupport.Delta
