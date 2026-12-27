import Rules.ProgressLeg
import Rules.ProgressDuel
import Rules.EventProgressBounds

namespace Rule.Progress
open Casting Deal Deal.Evidence Rule.Space Rule.Space.Cost Rule.Space.Safety Machine

theorem yes_eval {v} (good : yes v = true) : v = .ok (.b true) := by
  unfold yes at good
  split at good
  · rfl
  · contradiction

theorem same_pc {k j} (e : pcAt k = pcAt j) : k = j :=
  congrArg Control.Frame.address (Control.Work.run.inj (Control.Cursor.live.inj e).1)

/-- 提取实际一步的来源、入边守卫、绑定、命中出口和目的地。 -/
structure Transit (s t : State) (l : Label) (n : Normal) (env : Row) (g : E)
    (out : Machine.Exit) : Prop where
  pc : s.pc = pcAt n.node.key
  mem : n.node ∈ Round.program.nodes
  active : eval Round.program.library (view n.node.point s) [] n.node.guard = .ok (.b true)
  raw : step Round.program s l = .ok t
  run : execute Round.program s n l = .ok t
  bound : bindValues n.binding l.values = .ok env
  entry : (g,out) ∈ n.node.effect.exits
  guard : eval Round.program.library (view n.node.point s) (env ++ n.env) g = .ok (.b true)
  land : Machine.transfer Round.program.library (view n.node.point s) (env ++ n.env) [] out = .ok t.pc

theorem transit {c first s l t} (verified : verify Round.program = .ok ())
    (init : Flow.beginGame Round.program Round.extra c = .ok first)
    (reach : Reach Round.program first s) (edge : step Round.program s l = .ok t) :
    ∃ n env g out, Transit s t l n env g out := by
  obtain ⟨n,norm,_,run⟩ := edge_iff.mp edge
  rcases (Finale.round_prefix init reach).2 with ⟨k,pc⟩|⟨_,_,done⟩
  · obtain ⟨gs,_,tail,_⟩ := resolve_necessary verified (Invariant.reachable_layout init reach).1
      (normalized_at pc norm)
    obtain ⟨name,member,active⟩ := active_node gs
    obtain ⟨env,g,out,bound,mem,hit,land⟩ := Agree.taken_exit run
    rw [tail] at land
    exact ⟨n,env,g,out,by rw [name]; exact pc,member,yes_eval active,edge,run,bound,mem,hit,land⟩
  · simp [normalize,done] at norm

variable {s t : State} {l : Label} {n : Normal} {env : Row} {g : E} {out : Machine.Exit}

theorem Transit.arc (e : Transit s t l n env g out) :
    (⟨n.node.key,prompt n.node.offer,target out⟩ : Arc) ∈ Finale.roundGraph :=
  List.mem_flatMap.mpr ⟨n.node,e.mem,List.mem_map.mpr ⟨(g,out),e.entry,rfl⟩⟩

theorem Transit.jump (e : Transit s t l n env g out) {k} (pc : t.pc = pcAt k) :
    target out = .jump k := landed_at (Finale.round_flat _ e.arc) (pc ▸ e.land)

theorem Transit.link (e : Transit s t l n env g out) {k} (addr : target out = .jump k) :
    t.pc = pcAt k := by
  have hit := e.land
  match out with
  | .push (.unit ⟨_,[]⟩) =>
    cases addr
    exact (Except.ok.inj hit).symm
  | .endGame _ | .push (.unit ⟨_,_::_⟩) | .push (.batch ..) | .push (.thenDo ..) |
    .push (.invoke ..) | .pop | .ret _ => contradiction

def stableField (n : Node) (k : String) :=
  !((n.effect.pre ++ n.effect.patch).map Prod.fst).contains k

theorem Transit.unchanged (e : Transit s t l n env g out) {k}
    (test : stableField n.node k = true) : t.now.lookup k = s.now.lookup k :=
  kept_field e.run test

def singleWrite (n : Node) (k : String) (x : E) :=
  n.effect.pre.isEmpty && Agree.containsWrite n.effect.patch k x

theorem Transit.write (e : Transit s t l n env g out) {k x}
    (test : singleWrite n.node k x = true) :
    ∃ v, eval Round.program.library (view n.node.point s) (env ++ n.env) x = .ok v ∧
      t.now.lookup k = some v := by
  obtain ⟨one,hit⟩ := Bool.and_eq_true_iff.mp test
  exact simple_lookup e.run e.bound (List.isEmpty_iff.mp one) (Agree.containsWrite_mem hit)

def LocalEdge (s t : State) := ∃ l, reviewStep Round.program s Round.policy l = .ok t

end Rule.Progress
