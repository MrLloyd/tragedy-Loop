import Protagonist.ModuleRoundWalk
import Protagonist.ModuleRoundPast
import Protagonist.ModuleRoundInputs

/-! 段尾按真实轨迹切分成复原、轮初强制、提交及之后的附身路径。
    截断于选择或提交前的段不要求出现强制效果。 -/
namespace Joint.ModuleSupport.Delta.StartRound
open Rule Rule.Machine Rule.Space Rule.Space.Safety Rule.Space.Cost Rule.Casting Rule.Deal
  Rule.Deal.Evidence Rule.Progress Rule.Round Rule.Event.Evidence SlotRelation CastStage Origin
set_option maxRecDepth 25000
set_option maxHeartbeats 2900000

variable {j : Lean.Json} {root s t : State} {a : String} {n : Normal} {l : Label}
  {ms : List Message} {env : Row} {mid post : Snapshot} {raw wire : V}
  {old : List Message} {lib : Library} {snap : Snapshot}
variable {u x : State} {pre tail middle late : List Read} {e : Section} {r : Read}
    {z : Seed} {g : Input} {d : Digits} {cap i : Nat} {q : Query} {v : Joint.View}

variable {k : String} {y w : State} {xs ys : List Read}
def Passed (root s t : State) (k : String) :=
  Reach program root s ∧ ∃ n l ms, ActualStep s t n l ms ∧ n.node.key = k

theorem Passed.after (h : Passed root s t k) : Reach program root t := by
  obtain ⟨prev,_,_,_,act,_⟩ := h
  exact .extend prev act.edge

theorem Passed.leg (init : Flow.beginGame program extra j = .ok root)
    (h : Passed root s t k) : ∃ n l env guard dest,
    Transit s t l n env guard dest ∧ n.node.key = k := by
  obtain ⟨prev,_,_,_,act,key⟩ := h
  obtain ⟨_,_,_,leg⟩ := act.transit init prev
  exact ⟨_,_,_,_,_,leg,key⟩

theorem Passed.eq (init : Flow.beginGame program extra j = .ok root)
    (h : Passed root s t k) (name : String)
    (held : program.nodes.all fun n => n.key != k || stableField n name) :
    t.now.lookup name = s.now.lookup name := by
  obtain ⟨_,_,_,_,_,leg,key⟩ := h.leg init
  have check := List.all_eq_true.mp held _ leg.mem
  simp only [key,bne_self_eq_false,Bool.false_or] at check
  exact leg.unchanged check

theorem passed (init : Flow.beginGame program extra j = .ok root)
    (prev : Reach program root s) (pc : s.pc = pcAt k) (hop : Hop a s t xs) :
    Passed root s t k := by
  obtain ⟨_,_,_,norm,lab,ran,sent,_⟩ := hop.ran
  have act := ActualStep.mk norm lab ran sent
  obtain ⟨_,_,_,leg⟩ := act.transit init prev
  exact ⟨prev,_,_,_,act,same_pc (leg.pc.symm.trans pc)⟩

theorem unroll (walk : Trace a s t xs) :
    (s = t ∧ xs = []) ∨ ∃ u ys zs, Hop a s u ys ∧ Trace a u t zs ∧ xs = ys ++ zs := by
  induction walk with
  | nil => exact .inl ⟨rfl,rfl⟩
  | @next u t xs ys path hop ih =>
    right
    rcases ih with ⟨rfl,rfl⟩|⟨_,_,_,first,rest,rfl⟩
    · exact ⟨_,_,_,hop,.nil,by simp⟩
    · exact ⟨_,_,_,first,.next rest hop,by rw [List.append_assoc]⟩

def laterKeys := ["轮初尾","轮初步尾","轮初任意","轮初附身提交","轮初附身尾","轮初附身完成"]
def Later (x : State) := ∃ k ∈ laterKeys, x.pc = pcAt k
def Direct (n : Node) (k : String) := n.effect.exits.all fun g =>
  match target g.2 with | .jump dest => dest == k | _ => false
theorem straight : program.nodes.all fun n =>
    (n.key != "轮初强制" || Direct n "轮初提交") &&
    (n.key != "轮初提交" || Direct n "轮初尾") := by decide +kernel

theorem Passed.next (init : Flow.beginGame program extra j = .ok root)
    (h : Passed root s t k) (phase : k = "轮初强制" ∨ k = "轮初提交") :
    t.pc = pcAt (if k = "轮初强制" then "轮初提交" else "轮初尾") := by
  obtain ⟨n,_,_,_,dest,leg,key⟩ := h.leg init
  have ok := List.all_eq_true.mp straight _ leg.mem
  have go : Direct n.node (if k = "轮初强制" then "轮初提交" else "轮初尾") = true := by
    rcases phase with rfl|rfl <;> simp [key] at ok ⊢ <;> exact ok
  have entered := List.all_eq_true.mp go _ leg.entry
  apply leg.link
  cases eq : target dest <;> rw [eq] at entered <;> try contradiction
  rw [show _ = _ from beq_iff_eq.mp entered]


theorem exit_pc (init : Flow.beginGame program extra j = .ok root) (safe : Intact root)
    (data : PhaseSection root t a e s u x pre tail middle late) (ok : test e.start = true) :
    e.exit = none ∨ x.pc = pcAt "轮初任意" := by
  rcases data.ending with ⟨blank,_⟩ | ⟨r,y,_,_,hop,_,seen,change,_⟩
  · exact .inl blank
  obtain ⟨l,edge⟩ := hop.real
  obtain ⟨_,_,_,_,leg⟩ := transit Invariant.installed_verify init data.endAt edge
  have before := (received_time init (Finale.initial_control init).1 data.endAt data.seat safe).2.2
  have after := (received_time init (Finale.initial_control init).1 (.extend data.endAt edge) data.seat safe).2.2
  rcases (passage leg (remaining init safe data ok).1).2 with ⟨_,fixed⟩ | ⟨pc,_⟩
  · have same := (V.key.inj (Option.some.inj (before.symm.trans (fixed.symm.trans after)))).2
    simp [Read.changed,seen.before,seen.after,same] at change
  · exact .inr pc

structure Sheet (root s u : State) (a : String) (e : Section) : Prop where
  reset : Passed root s u "复原"
  pc : s.pc = pcAt "复原"
  next : u.pc = pcAt "轮初强制"
  face : SeenPanel s u a e.start
  cycle : e.start.post.cycle = loopN s
  seat : a ∈ who

theorem sheet (init : Flow.beginGame program extra j = .ok root) (safe : Intact root)
    (data : PhaseSection root t a e s u x pre tail middle late) (ok : test e.start = true) :
    Sheet root s u a e := by
  obtain ⟨_,_,_,act,_,pc,key,_,cy,same,seen⟩ := source init data.pre safe data.entry ok
  obtain ⟨_,_,_,leg⟩ := act.transit init data.pre
  exact ⟨⟨data.pre,_,_,_,act,key⟩,pc,onward leg pc,seen,same.trans cy,data.seat⟩

def Remainder (root y x : State) (a : String) :=
  Reach program root y ∧ y.pc = pcAt "轮初尾" ∧ (Received y a).phase = "轮初" ∧
    ∃ xs, Trace a y x xs ∧ Unchanged xs

theorem opening_cases (init : Flow.beginGame program extra j = .ok root) (safe : Intact root)
    (data : PhaseSection root t a e s u x pre tail middle late) (ok : test e.start = true) :
    (e.exit = none ∧ (u = x ∨ Passed root u x "轮初强制")) ∨
      ∃ y w, Passed root u y "轮初强制" ∧ Passed root y w "轮初提交" ∧ Remainder root w x a := by
  have start := sheet init safe data ok
  have exitAt := exit_pc init safe data ok
  rcases unroll data.walk with ⟨rfl,_⟩|⟨y,xs,ys,first,rest,eq⟩
  · exact .inl ⟨exitAt.resolve_right fun h => (by decide : "轮初强制" ≠ "轮初任意")
      (same_pc (start.next.symm.trans h)),.inl rfl⟩
  have act := passed init data.after start.next first
  have pc : y.pc = pcAt "轮初提交" := act.next init (.inl rfl)
  rcases unroll rest with ⟨rfl,_⟩|⟨w,zs,ws,second,ending,eq'⟩
  · exact .inl ⟨exitAt.resolve_right fun h => (by decide : "轮初提交" ≠ "轮初任意")
      (same_pc (pc.symm.trans h)),.inr act⟩
  have commit := passed init act.after pc second
  refine .inr ⟨y,w,act,commit,commit.after,commit.next init (.inr rfl),?_,ws,ending,?_⟩
  · have path : Trace a u w (xs ++ zs) := .next (by simpa using Trace.next Trace.nil first) second
    rw [data.intermediate path (ys := ws) (by rw [eq,eq',List.append_assoc])]
    exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp ok).2
  · intro r m
    apply data.stable
    rw [data.body,eq,eq']
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ m)))


theorem later_graph : program.nodes.all fun n => !laterKeys.contains n.key ||
    (stableField n "meter" && stableField n "tokens" &&
      n.effect.exits.all fun q => match target q.2 with
        | .jump k => !inside.contains k || laterKeys.contains k
        | _ => true) := by decide +kernel

theorem Remainder.induct (init : Flow.beginGame program extra j = .ok root)
    (safe : Intact root) (seat : a ∈ who) (h : Remainder root y x a)
    (P : State → Prop) (initial : P y)
    (step : ∀ ⦃s t n l ms env guard dest k⦄, Reach program root s →
      ActualStep s t n l ms → Transit s t l n env guard dest →
      n.node.key ∈ laterKeys → t.pc = pcAt k → k ∈ laterKeys → P s → P t) : P x := by
  suffices Later x ∧ P x from this.2
  obtain ⟨prev,pc,phase,xs,path,quiet⟩ := h
  induction path with
  | nil => exact ⟨⟨_,by decide,pc⟩,initial⟩
  | @next s t xs ys walk hop ih =>
    obtain ⟨⟨name,mem,whereAt⟩,holds⟩ := ih (fun _ m => quiet _ (List.mem_append_left _ m))
    have prior := walk.after prev
    obtain ⟨n,_,ms,norm,lab,ran,sent,_⟩ := hop.ran
    have act := ActualStep.mk norm lab ran sent
    obtain ⟨_,_,_,leg⟩ := act.transit init prior
    have key := same_pc (leg.pc.symm.trans whereAt)
    subst name
    have on : Inside y := ⟨_,by decide,pc⟩
    obtain ⟨⟨k,enabled,post⟩,_⟩ := partial_walk init safe seat prev on phase (.next walk hop) quiet
    have shape := List.all_eq_true.mp later_graph _ leg.mem
    simp only [List.contains_iff_mem.mpr mem,Bool.not_true,Bool.false_or,Bool.and_eq_true] at shape
    have curve := List.all_eq_true.mp shape.2 _ leg.entry
    rw [leg.jump post] at curve
    have destKey : k ∈ laterKeys := by simpa [enabled] using curve
    exact ⟨⟨_,destKey,post⟩,step prior act leg mem post destKey holds⟩

theorem Remainder.constant (init : Flow.beginGame program extra j = .ok root)
    (safe : Intact root) (seat : a ∈ who) (h : Remainder root y x a) :
    x.now.lookup "meter" = y.now.lookup "meter" ∧ x.now.lookup "tokens" = y.now.lookup "tokens" := by
  refine h.induct init safe seat (fun t => t.now.lookup "meter" = y.now.lookup "meter" ∧
    t.now.lookup "tokens" = y.now.lookup "tokens") ⟨rfl,rfl⟩ ?_
  intro s t n l ms env guard dest k _ _ leg mem _ _ hold
  have shape := List.all_eq_true.mp later_graph _ leg.mem
  simp only [List.contains_iff_mem.mpr mem,Bool.not_true,Bool.false_or,Bool.and_eq_true] at shape
  exact ⟨(leg.unchanged shape.1.1).trans hold.1,(leg.unchanged shape.1.2).trans hold.2⟩

end Joint.ModuleSupport.Delta.StartRound
