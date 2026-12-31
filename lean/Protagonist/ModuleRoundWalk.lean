import Protagonist.ModuleRoundCourse

/-! 轮初段中所有未换相的完整原步限于 10–14、60–62。
    换相出口必须是 14 选择结束，截断时不假设该出口存在。 -/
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

def inside := ["轮初强制","轮初提交","轮初尾","轮初步尾","轮初任意",
    "轮初附身提交","轮初附身尾","轮初附身完成"]
def Inside (s : State) := ∃ k ∈ inside, s.pc = pcAt k
def choice (n : Node) := singleWrite n "phase" (.cond hostEnd (txt "1") (f "phase"))
def route (n : Node) (g : E) : Rule.Space.Cost.Target → Bool
  | .jump k =>
    (n.key != "复原" || k == "轮初强制") &&
    (!inside.contains n.key || (n.point != 6 &&
      ((inside.contains k &&
        (stableField n "phase" || (choice n && sameE g (no hostEnd)))) ||
       (n.key == "轮初任意" && k == "登场" && choice n && sameE g hostEnd))))
  | _ => n.key != "复原" && !inside.contains n.key

theorem routes : program.nodes.all fun n => n.effect.exits.all fun q =>
    route n q.1 (target q.2) := by decide +kernel
variable {guard : E} {out : Machine.Exit}

theorem onward (edge : Transit s t l n env guard out) (start : s.pc = pcAt "复原") :
    t.pc = pcAt "轮初强制" := by
  have key := same_pc (edge.pc.symm.trans start)
  have ok := List.all_eq_true.mp (List.all_eq_true.mp routes _ edge.mem) (guard,out) edge.entry
  apply edge.link
  cases h : target out <;> rw [h] at ok <;> simp [route,key] at ok
  rw [ok.1]

theorem passage (edge : Transit s t l n env guard out) (on : Inside s) :
    n.node.point ≠ 6 ∧ ((Inside t ∧ t.now.lookup "phase" = s.now.lookup "phase") ∨
      (s.pc = pcAt "轮初任意" ∧ t.pc = pcAt "登场" ∧
      t.now.lookup "phase" = some (.key "文本" "1"))) := by
  obtain ⟨k,m,pc⟩ := on
  have key := same_pc (edge.pc.symm.trans pc)
  subst k
  have ok := List.all_eq_true.mp (List.all_eq_true.mp routes _ edge.mem) (guard,out) edge.entry
  cases h : target out <;> rw [h] at ok <;> simp [route,m] at ok
  have dest := edge.link h
  refine ⟨ok.2.1,?_⟩
  rcases ok.2.2 with ⟨next,fixed | ⟨write,check⟩⟩|⟨⟨⟨key,target⟩,write⟩,check⟩
  · exact .inl ⟨⟨_,next,dest⟩,edge.unchanged fixed⟩
  · obtain ⟨v,read,done⟩ := edge.write write
    have noHost := edge.guard
    rw [sameE_eq check] at noHost
    have block := Rule.Event.Evidence.flip_exact (b := hostEnd) (.inl rfl) noHost
    rw [eval.eq_6,block] at read
    change eval _ _ _ (f "phase") = _ at read
    rw [f,eval.eq_3,readAt] at read
    have val := need_hit read
    have grantAll : program.nodes.all (fun n => !choice n || n.point == 14) = true := by decide +kernel
    have point := List.all_eq_true.mp grantAll _ edge.mem
    simp [write] at point
    rw [point,window (t := Casting.textT) (by decide +kernel)] at val
    exact .inl ⟨⟨_,next,dest⟩,done.trans val.symm⟩
  · obtain ⟨v,read,done⟩ := edge.write write
    have yes := edge.guard
    rw [sameE_eq check] at yes
    rw [eval.eq_6,yes] at read
    change eval _ _ _ (txt "1") = _ at read
    rw [txt,E.key,eval.eq_1] at read
    cases read
    exact .inr ⟨pc.trans (congrArg pcAt key),dest.trans (congrArg pcAt target),done⟩


theorem no_gifts {xs : List Read} (init : Flow.beginGame program extra j = .ok root)
    (prev : Reach program root s) (on : Inside s) (hop : Hop a s t xs) :
    ∀ r ∈ xs, r.kind ≠ "授予" := by
  obtain ⟨n,l,ms,norm,lab,ran,sent,rfl⟩ := hop.ran
  obtain ⟨_,_,_,leg⟩ := (ActualStep.mk norm lab ran sent).transit init prev
  obtain ⟨_,_,_,_,_,_,h⟩ := from_step init prev norm lab sent
  intro r mem kind
  have point := (Tagged.receipt init prev h mem (by
    change Action.relevant r.msg = true
    have k : r.msg.1 = "授予" := kind
    simp [Action.relevant,k])).1
  rw [kind] at point
  have shape (i : Nat) : Tagged.allowed i "授予" = (i == 6) := rfl
  rw [shape,beq_iff_eq] at point
  exact (passage leg on).1 point

theorem partial_walk {xs : List Read} (init : Flow.beginGame program extra j = .ok root)
    (safe : Intact root) (seat : a ∈ who) (prev : Reach program root s) (on : Inside s)
    (phase : (Received s a).phase = "轮初") (path : Trace a s t xs) (quiet : Unchanged xs) :
    Inside t ∧ ∀ r ∈ xs, r.kind ≠ "授予" := by
  induction path with
  | nil => exact ⟨on,by simp⟩
  | @next u t xs ys walk hop ih =>
    have old : Unchanged xs := fun _ m => quiet _ (List.mem_append_left _ m)
    have before := walk.after prev
    obtain ⟨inside,non⟩ := ih old
    refine ⟨?_,List.forall_mem_append.mpr ⟨non,no_gifts init before inside hop⟩⟩
    obtain ⟨l,edge⟩ := hop.real
    obtain ⟨_,_,_,_,leg⟩ := transit Invariant.installed_verify init before edge
    rcases (passage leg inside).2 with done | ⟨_,_,new⟩
    · exact done.1
    have field := (received_time init (Finale.initial_control init).1 (.extend before edge) seat safe).2.2
    rw [(walk.chain.append hop.chain).same quiet,phase] at field
    exact False.elim ((by decide : "轮初" ≠ "1") (V.key.inj (Option.some.inj (field.symm.trans new))).2)

theorem remaining (init : Flow.beginGame program extra j = .ok root) (safe : Intact root)
    (h : PhaseSection root t a e s u x pre tail middle late) (ok : test e.start = true) :
    Inside x ∧ ∀ r, r.kind = "授予" → (r ∈ e.body ↔ r ∈ tail) := by
  obtain ⟨_,_,_,act,_,pc,_,_,_,_,seen⟩ := source init h.pre safe h.entry ok
  obtain ⟨_,_,_,leg⟩ := act.transit init h.pre
  have here : Inside u := ⟨_,by decide,onward leg pc⟩
  have phase := beq_iff_eq.mp (Bool.and_eq_true_iff.mp ok).2
  rw [seen.after] at phase
  obtain ⟨ending,none⟩ := partial_walk init safe h.seat h.after here phase h.walk (by
    intro r m
    apply h.stable
    rw [h.body]
    exact List.mem_append_left _ (List.mem_append_right _ m))
  have final : ∀ r ∈ late, r.kind ≠ "授予" := by
    rcases h.ending with ⟨_,rfl,_⟩|⟨_,_,_,_,hop,_⟩
    · simp
    · exact fun _ m => no_gifts init h.endAt ending hop _ (List.mem_append_left _ m)
  refine ⟨ending,?_⟩
  intro r kind
  rw [h.body,List.mem_append,List.mem_append]
  exact ⟨fun m => (m.resolve_right (fun x => final r x kind)).resolve_right
    (fun x => none r x kind),fun m => Or.inl (Or.inl m)⟩

end Joint.ModuleSupport.Delta.StartRound
