import Rules.ZonePlay
namespace Rule.Zone
open Casting Deal Deal.Evidence Space Space.Cost Space.Safety Machine Invariant Round

open Event.Evidence
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

def rest (k : String) := stage k == .ready || stage k == .outside
def fresh (k : String) := stage k != .revealed
def resetWitness := expr "G6.清证"
def witnessKind (n : Node) :=
  match writer n.key with
  | .deal => Agree.containsWrite n.effect.pre "placedAt" resetWitness &&
      !(n.effect.patch.map Prod.fst).contains "placedAt"
  | .clear => Source.has n "placedAt" resetWitness
  | .unchanged | .grant | .reveal => frame n "placedAt"
  | _ => true

def linkAt (k : String) : Target → Bool
  | .nested => false
  | .done => true
  | .jump next =>
    match writer k with
    | .unchanged => rest k == rest next && fresh k == fresh next
    | .reveal => !rest next && !fresh next
    | .host | .player0 | .player1 | .player2 => !rest next && fresh next
    | _ => rest next

def tracing (n : Node) :=
  witnessKind n && n.effect.exits.all fun e => linkAt n.key (target e.2)

theorem checked : program.nodes.all tracing = true := by decide +kernel

theorem checks {n : Node} (m : n ∈ program.nodes) : witnessKind n = true ∧
    ∀ g out, (g,out) ∈ n.effect.exits → linkAt n.key (target out) = true := by
  obtain ⟨w,h⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked _ m)
  exact ⟨w,fun g out x => List.all_eq_true.mp h (g,out) x⟩

theorem next_link {s} {n : Normal} {l u k} (m : n.node ∈ program.nodes)
    (exec : execute program s n l = .ok u) (pc : u.pc = pcAt k) :
    linkAt n.node.key (.jump k) = true := by
  obtain ⟨g,out,env,h,land⟩ := exit_used exec
  have check := (checks m).2 g out h
  rw [pc] at land
  generalize n.tail = tail at land
  match out with
  | .push (.unit ⟨_,[]⟩) => cases land; exact check
  | .endGame _ =>
    rw [Machine.transfer] at land
    obtain ⟨_,_,h⟩ := ok_bind land
    obtain ⟨seats,_,h⟩ := ok_bind h
    cases seats <;> cases h
  | .push (.unit ⟨_,_::_⟩) | .push (.batch ..) | .push (.thenDo ..) |
    .push (.invoke ..) | .pop | .ret _ => contradiction

theorem log_zero {s env v u} (run : eval program.library s env resetWitness = .ok v)
    (seen : u.now.lookup "placedAt" = some v) : Log u [] := by
  have h : Linked program.library "G6.清证" "_单位" (.empty .seq witnessT) := ⟨_,_,rfl,rfl,rfl⟩
  rw [resetWitness,Progress.unit_call h,E.empty,eval.eq_1] at run
  cases run
  exact seen

theorem reset_log {s} {n : Normal} {l u} (full : Complete program.schema (snapshot s))
    (m : n.node ∈ program.nodes) (exec : execute program s n l = .ok u)
    (a : writer n.node.key = .deal ∨ writer n.node.key = .clear) : Log u [] := by
  have w := (checks m).1
  rcases a with kind|kind <;> simp only [witnessKind,kind] at w
  · obtain ⟨e,h⟩ := Bool.and_eq_true_iff.mp w
    obtain ⟨_,_,r,t⟩ := pre_lookup exec (Agree.containsWrite_mem e) (by simpa using h)
    exact log_zero r t
  obtain ⟨_,_,bound,_⟩ := executed_event exec
  obtain ⟨_,_,_,_,e,t⟩ := Source.committed full m exec bound w
  exact log_zero e t

end Rule.Zone
