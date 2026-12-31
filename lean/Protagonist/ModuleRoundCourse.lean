import Protagonist.ModuleRoundEntry

/-! 每一个轮内状态的同轮复原来源。路径保存所有整步，含静默步；
    边的循环号不变且源点不落在下轮准备或答题阶段。 -/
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

def outside := beforeReset ++ ["整组推理"]

def follows (n : Node) : Rule.Space.Cost.Target → Bool
  | .jump dest =>
    (dest != "复原" || (Rule.Source.has n "phase" (txt "复原") ||
        Rule.Source.has n "phase" (.cond Flow.x (txt "决战准备") (txt "复原")))) &&
    (outside.contains dest || (stableField n "loop" &&
      (!outside.contains n.key ||
       (n.key == "复原" && dest == "轮初强制" && preReset n "phase" (.key "文本" "轮初")))))
  | _ => true

theorem arcs : program.nodes.all fun n => n.effect.exits.all fun q =>
    follows n (target q.2) := by decide +kernel

theorem prior (init : Flow.beginGame program extra j = .ok root)
    (prev : Reach program root s) (pc : s.pc = pcAt "复原") :
    s.now.lookup "phase" ≠ some (.key "文本" "轮初") := by
  intro eq
  cases prev with
  | initial => exact False.elim ((by decide : "首队长" ≠ "复原")
      (same_pc ((Finale.initial_control init).2.symm.trans pc)))
  | @extend s t l prev edge =>
    obtain ⟨_,_,g,out,h⟩ := transit Invariant.installed_verify init prev edge
    have good := List.all_eq_true.mp (List.all_eq_true.mp arcs _ h.mem) (g,out) h.entry
    rw [h.jump pc] at good
    replace good := (Bool.and_eq_true_iff.mp good).1
    simp only [bne_self_eq_false,Bool.false_or,Bool.or_eq_true] at good
    have full := (Invariant.reachable_layout init prev).1
    rcases good with one|two
    · obtain ⟨_,_,_,_,read,done⟩ := Rule.Source.committed full h.mem h.run h.bound one
      rw [txt,E.key,eval.eq_1] at read
      cases read
      exact (by decide : "复原" ≠ "轮初") (V.key.inj (Option.some.inj (done.symm.trans eq))).2
    · obtain ⟨_,_,_,_,read,done⟩ := Rule.Source.committed full h.mem h.run h.bound two
      rcases Event.Bound.cond_result read with a|b
      · rw [txt,E.key,eval.eq_1] at a
        cases a
        exact (by decide : "决战准备" ≠ "轮初") (V.key.inj (Option.some.inj (done.symm.trans eq))).2
      · rw [txt,E.key,eval.eq_1] at b
        cases b
        exact (by decide : "复原" ≠ "轮初") (V.key.inj (Option.some.inj (done.symm.trans eq))).2

inductive Course (a : String) (u : State) : State → List Read → Prop where
  | nil : Course a u u []
  | next {x t xs ys} : Course a u x xs → Hop a x t ys →
      (∃ k, x.pc = pcAt k ∧ k ∉ outside) → loopN t = loopN x → Course a u t (xs ++ ys)

variable {xs : List Read}
theorem Course.trace (h : Course a u t xs) : Trace a u t xs := by
  induction h with
  | nil => exact .nil
  | next _ hop _ _ ih => exact .next ih hop

theorem Course.cycle (h : Course a u t xs) : loopN t = loopN u := by
  induction h with
  | nil => rfl
  | next _ _ _ eq ih => exact eq.trans ih

structure During (root : State) (a : String) (t s u : State)
    (pre : List Read) (r : Read) (tail xs : List Read) : Prop where
  prev : Reach program root s
  step : Hop a s u (pre ++ r :: tail)
  ok : test r = true
  beginAt : s.pc = pcAt "复原"
  later : u.pc = pcAt "轮初强制"
  seen : SeenPanel s u a r
  course : Course a u t xs
  cycle : loopN s = loopN t
  time : r.post.cycle = loopN t


theorem during (init : Flow.beginGame program extra j = .ok root)
    (safe : Intact root) (seat : a ∈ who) (reach : Reach program root t)
    {k} (pc : t.pc = pcAt k) (late : k ∉ outside) :
    ∃ s u pre r tail xs, During root a t s u pre r tail xs := by
  induction reach generalizing k with
  | initial =>
    have eq := same_pc ((Finale.initial_control init).2.symm.trans pc)
    subst k
    exact False.elim (late (by decide))
  | @extend s t l prev edge ih =>
    obtain ⟨n,ms,act⟩ := advance_step edge
    obtain ⟨env,g,out,leg⟩ := act.transit init prev
    have good := List.all_eq_true.mp (List.all_eq_true.mp arcs _ leg.mem) (g,out) leg.entry
    rw [leg.jump pc] at good
    replace good := (Bool.and_eq_true_iff.mp good).2
    simp only [Bool.or_eq_true,List.contains_iff_mem,late,false_or,Bool.and_eq_true,
      Bool.not_eq_true',Bool.eq_false_iff,beq_iff_eq] at good
    have same : loopN t = loopN s := by rw [loopN,loopN,Invariant.nat,Invariant.nat,leg.unchanged good.1]
    have hop : Hop a s t (slice s a ms) := ⟨_,_,_,act.norm,act.lab,act.ran,act.sent,rfl⟩
    rcases good.2 with inside|⟨⟨key,dest⟩,w⟩
    · have inside : n.node.key ∉ outside := fun m => inside (List.contains_iff_mem.mpr m)
      obtain ⟨p,u,b,r,c,xs,h⟩ := ih leg.pc inside
      exact ⟨p,u,b,r,c,xs ++ slice s a ms,h.prev,h.step,h.ok,h.beginAt,h.later,h.seen,
        .next h.course hop ⟨_,leg.pc,inside⟩ same,h.cycle.trans same.symm,h.time.trans same.symm⟩
    have start := leg.pc.trans (congrArg pcAt key)
    have endAt := pc.trans (congrArg pcAt dest)
    have before := received_time init (Finale.initial_control init).1 prev seat safe
    have after := received_time init (Finale.initial_control init).1 (.extend prev edge) seat safe
    have new : (Received t a).phase = "轮初" :=
      (V.key.inj (Option.some.inj (after.2.2.symm.trans (Rule.Event.Evidence.cleared leg.run w)))).2
    have diff : ∃ r ∈ slice s a ms, r.changed = true := by
      apply Classical.byContradiction
      intro no
      have eq := hop.chain.same fun r hr ok => no ⟨r,hr,ok⟩
      apply prior init prev start
      rw [before.2.2,←eq,new]
    obtain ⟨r,mem,ch⟩ := diff
    obtain ⟨_,seen⟩ := hop.panel init prev safe mem (hop.changed mem ch)
    have ok : test r = true := by simp [test,ch,seen.after,new]
    obtain ⟨b,c,rows⟩ := List.append_of_mem mem
    have stamp := entry init safe prev act mem ok
    exact ⟨s,t,b,r,c,[],prev,rows ▸ hop,ok,start,endAt,seen,.nil,same.symm,
       stamp.2.2.2.2.1.trans (stamp.2.2.2.1.trans same.symm)⟩

theorem follow {r s t : State} (h : Reach program r s) (g : Reach program s t) :
    Reach program r t := by
  induction g with
  | initial => exact h
  | extend _ edge ih => exact .extend ih edge

theorem During.first (h : During root v.seat t s u pre r tail xs)
    (dec : Decoded z g cap i d) (init : Start q (d.json z g) root)
    (rest : Reach program t x) (other : q.header.m ≠ "FS") :
    ∃ e ∈ (observed x q v).starts, (observed x q v).first (loopN t) = some e ∧
      e.start.post = Received u v.seat := by
  obtain ⟨n,l,ms,norm,lab,ran,sent,eq⟩ := h.step.ran
  have after := follow h.course.trace.reach rest
  have all := follow (.extend h.prev (edge_iff.mpr ⟨_,norm,lab,ran⟩)) after
  have read := (active_reads (Finale.initial_control init.1).1 all v.seat r).mpr
    ⟨_,_,_,_,_,h.prev,norm,lab,ran,sent,by rw [←eq]; simp,after⟩
  obtain ⟨a,b,rows⟩ := List.append_of_mem read
  have mem := (starts_mem (t := x) (v := v) other).mpr
    ((sections_iff _ _ _).mpr ⟨a,r,b,rows,h.ok,rfl⟩)
  obtain ⟨e,first,matchRow⟩ := first_post dec init all other mem
  change (observed x q v).first r.post.cycle = some e at first
  rw [h.time] at first
  exact ⟨e,List.mem_of_find?_eq_some first,first,matchRow.trans h.seen.after⟩

end Joint.ModuleSupport.Delta.StartRound
