import Rules.ProgressFront

namespace Rule.Progress
open Casting Rule.Space Rule.Space.Cost Rule.Space.Safety Machine

def returnsTo := ["五任意","六友好"]
def stillFields := ["loop","day","leader"]
def nearby (k : String) := returnsTo.any (fronts k).contains
def unchangedBetween (n : Node) (g : E) : Target → Bool
  | .jump k => !openRoom n.key || !nearby k ||
    (inPlace n g && stillFields.all (stableField n) && (openRoom k || returnsTo.contains k))
  | _ => true

set_option maxRecDepth 25000 in
set_option maxHeartbeats 5000000 in
theorem still_graph : Round.program.nodes.all (fun n => n.effect.exits.all
    (fun e => unchangedBetween n e.1 (target e.2))) = true := by decide +kernel

def SameReading (s t : State) :=
  ∀ key ∈ ["phase","loop","day","leader"], t.now.lookup key = s.now.lookup key

theorem still_step {s t n l env g out k}
    (one : Transit s t l n env g out)
    (start : openRoom n.node.key = true)
    (dest : t.pc = pcAt k) (able : nearby k = true) :
    SameReading s t ∧ (openRoom k = true ∨ k ∈ returnsTo) := by
  have rule : unchangedBetween n.node g (target out) = true :=
    List.all_eq_true.mp (List.all_eq_true.mp still_graph _ one.mem) (g,out) one.entry
  simp only [one.jump dest,unchangedBetween,start,able,Bool.not_true,Bool.false_or,
    Bool.and_eq_true,Bool.or_eq_true,List.contains_iff_mem] at rule
  refine ⟨?_,rule.2⟩
  intro field mem
  rcases List.mem_cons.mp mem with rfl|known
  · exact one.tail_keep rule.1.1
  · exact one.unchanged (List.all_eq_true.mp rule.1.2 _ known)

theorem leg_fixed {c first s t j k}
    (verified : verify Round.program = .ok ())
    (init : Flow.beginGame Round.program Round.extra c = .ok first)
    (reach : Reach Round.program first s)
    (path : Leg s t) (pc : t.pc = pcAt k) (keys : k ∈ ["五任意","六友好"])
    (src : s.pc = pcAt j) (room : openRoom j = true) :
    ∀ key ∈ ["phase","loop","day","leader"], t.now.lookup key = s.now.lookup key := by
  have subset : returnsTo ⊆ stops := by decide
  induction path generalizing j with
  | halt => exact fun _ _ => rfl
  | step _ edge next ih =>
    have raw := (reviewStep_iff.mp edge).1
    have later := Reach.extend reach raw
    obtain ⟨i,atI⟩ := next.live init later pc
    have near : nearby i = true := List.any_eq_true.mpr ⟨k,keys,List.contains_iff_mem.mpr
      (path_front verified init later next atI pc (subset keys))⟩
    obtain ⟨_,_,_,_,one⟩ := transit verified init reach raw
    rw [← same_pc (one.pc.symm.trans src)] at room
    obtain ⟨same,valid|stop⟩ := still_step one room atI near
    · exact fun key h => (ih later pc atI valid key h).trans (same key h)
    · cases next with
      | halt => exact same
      | step off _ _ => exact False.elim (off _ (subset stop) atI)

end Rule.Progress
