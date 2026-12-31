import Protagonist.ModulePlacedReset
import Protagonist.ModulePhaseSection

/-! 任一完整授权列的“轮初”段首，唯一来自本轮正式第 6 步。 -/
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

def test (r : Read) := r.changed && r.post.phase == "轮初"

theorem restoreOnly : program.nodes.all fun n =>
    (n.key == "复原" && n.point == 6 && stableField n "loop") || beforePhase "轮初" n := by
  decide +kernel

theorem entry (init : Flow.beginGame program extra j = .ok root) (safe : Intact root)
    (prev : Reach program root s) (act : ActualStep s t n l ms)
    (mem : r ∈ slice s a ms) (ok : test r = true) :
    s.pc = pcAt "复原" ∧ n.node.key = "复原" ∧ n.node.point = 6 ∧
    r.prior.cycle = loopN s ∧ r.post.cycle = r.prior.cycle ∧ SeenPanel s t a r := by
  have hop : Hop a s t (slice s a ms) := ⟨_,_,_,act.norm,act.lab,act.ran,act.sent,rfl⟩
  obtain ⟨change,phase⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨auth,seen⟩ := hop.panel init prev safe mem (hop.changed mem change)
  have old := received_time init (Finale.initial_control init).1 prev auth safe
  have new := received_time init (Finale.initial_control init).1 (.extend prev act.edge) auth safe
  obtain ⟨_,_,_,edge⟩ := act.transit init prev
  have checked := List.all_eq_true.mp restoreOnly _ edge.mem
  simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at checked
  rcases checked with ⟨⟨key,point⟩,fixed⟩|before
  · refine ⟨edge.pc.trans (congrArg pcAt key),key,point,?_,?_,seen⟩
    · rw [seen.before,loopN,Invariant.nat,old.1]
    · rw [seen.before,seen.after]
      exact (V.n.inj (Option.some.inj (new.1.symm.trans ((edge.unchanged fixed).trans old.1))))
  · have right := new.2.2
    rw [←seen.after,beq_iff_eq.mp phase] at right
    have left := phase_previous edge (Invariant.reachable_layout init prev).1 right before
    rw [old.2.2] at left
    have eq := (V.key.inj (Option.some.inj left)).2
    simp [Read.changed,seen.before,eq,beq_iff_eq.mp phase] at change

theorem source (init : Flow.beginGame program extra j = .ok root)
    (prev : Reach program root s) (safe : Intact root)
    (hop : Hop a s t (pre ++ r :: tail)) (ok : test r = true) :
    ∃ n l ms, ActualStep s t n l ms ∧ pre ++ r :: tail = slice s a ms ∧
    s.pc = pcAt "复原" ∧ n.node.key = "复原" ∧ n.node.point = 6 ∧
    r.prior.cycle = loopN s ∧ r.post.cycle = r.prior.cycle ∧ SeenPanel s t a r := by
  obtain ⟨n,l,ms,norm,lab,ran,sent,rows⟩ := hop.ran
  have act : ActualStep s t n l ms := ⟨norm,lab,ran,sent⟩
  exact ⟨n,l,ms,act,rows,entry init safe prev act (by rw [←rows];simp) ok⟩

theorem starts_mem (other : q.header.m ≠ "FS") :
    e ∈ (observed t q v).starts ↔
      e ∈ sections test (records {} 0 (visible t v.seat)) := by
  simp [observed,other,extract];rfl

theorem valid (other : q.header.m ≠ "FS") (mem : e ∈ (observed t q v).starts) :
    test e.start = true := by
  obtain ⟨_,_,_,_,ok,rfl⟩ := (sections_iff _ _ _).mp ((starts_mem other).mp mem)
  exact ok

theorem current (dec : Decoded z g cap i d) (init : Start q (d.json z g) root)
    (reach : Reach program root t) (other : q.header.m ≠ "FS")
    (mem : e ∈ (observed t q v).starts) :
    ∃ s u x pre tail middle late, PhaseSection root t v.seat e s u x pre tail middle late ∧
      SeenPanel s u v.seat e.start ∧ Silent pre ∧ Silent tail :=
  changed_section init.1 reach (intact_origin dec init) ((starts_mem other).mp mem)
    (Bool.and_eq_true_iff.mp (valid other mem)).1


theorem early (init : Flow.beginGame program extra j = .ok root)
    (safe : Intact root) (reach : Reach program root t) (auth : a ∈ who)
    {k} (pc : t.pc = pcAt k) (start : k ∈ startKeys)
    (mem : r ∈ records {} 0 (visible t a)) (ok : test r = true) :
    r.prior.cycle < loopN t := by
  induction reach generalizing k with
  | initial => simp [visible,(Finale.initial_control init).1,records] at mem
  | @extend s t l prev edge ih =>
    obtain ⟨n,ms,act⟩ := advance_step edge
    obtain ⟨env,g,out,e⟩ := act.transit init prev
    have checked := List.all_eq_true.mp (List.all_eq_true.mp key_routes _ e.mem) (g,out) e.entry
    rw [e.jump pc] at checked
    have before := (Bool.and_eq_true_iff.mp checked).1
    simp only [List.contains_iff_mem.mpr start,Bool.not_true,Bool.false_or,Bool.and_eq_true,
      Bool.or_eq_true,Bool.not_eq_true',Bool.eq_false_iff,beq_iff_eq,List.contains_iff_mem] at before
    rw [act.rows] at mem
    have exits : program.nodes.all fun n => n.point != 6 || n.effect.exits.all fun q =>
        match target q.2 with | .jump dest => !startKeys.contains dest | _ => true := by decide +kernel
    have old := (List.mem_append.mp mem).resolve_right (by
      intro fresh
      have check := List.all_eq_true.mp exits _ e.mem
      simp only [(entry init safe prev act fresh ok).2.2.1,bne_self_eq_false,Bool.false_or] at check
      have branch := List.all_eq_true.mp check (g,out) e.entry
      rw [e.jump pc] at branch
      simp [start] at branch)
    have advance := e.loop_advance (Invariant.reachable_layout init prev).1
    rcases before.2 with oldPC|⟨split,route⟩
    · exact Nat.lt_of_lt_of_le (ih e.pc oldPC old) advance.1
    have jump : t.pc = pcAt "商议" ∨ t.pc = pcAt "手下初区" := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at route
      rcases route with rfl|rfl <;> simp [pc]
    exact Nat.lt_of_le_of_lt (cycle_seen init safe prev auth old)
      (advance.2.2 (e.pc.trans (congrArg pcAt split)) jump)


def UniqueOpen (records : List Read) := ∀ x ∈ records, test x = true →
  ∀ y ∈ records, test y = true → x.post.cycle = y.post.cycle → x.post = y.post

theorem older (init : Flow.beginGame program extra j = .ok root) (safe : Intact root)
    (reach : Reach program root t) (a : String) :
    ∀ r ∈ records {} 0 (visible t a), test r = true → r.post.cycle = r.prior.cycle := by
  intro r mem ok
  obtain ⟨s,u,n,l,ms,prev,norm,lab,ran,sent,hit,_⟩ :=
    (active_reads (Finale.initial_control init).1 reach _ _).mp mem
  exact (entry init safe prev ⟨norm,lab,ran,sent⟩ hit ok).2.2.2.2.1

theorem unique (init : Flow.beginGame program extra j = .ok root) (safe : Intact root)
    (reach : Reach program root t) (auth : a ∈ who) :
    UniqueOpen (records {} 0 (visible t a)) := by
  induction reach with
  | initial => simp [UniqueOpen,visible,(Finale.initial_control init).1,records]
  | @extend s t l prev edge ih =>
    obtain ⟨n,ms,act⟩ := advance_step edge
    have fresh (x) (mem : x ∈ slice s a ms) (testX : test x = true) :
        s.pc = pcAt "复原" ∧ x.post.cycle = loopN s ∧ x.post = Received t a := by
      obtain ⟨pc,_,_,cy,after,seen⟩ := entry init safe prev act mem testX
      exact ⟨pc,after.trans cy,seen.after⟩
    have old (x) (mem : x ∈ records {} 0 (visible s a)) (testX : test x = true)
        (pc : s.pc = pcAt "复原") : x.post.cycle < loopN s := by
      rw [older init safe prev a _ mem testX]
      exact early init safe prev auth pc (by decide) mem testX
    rw [act.rows]
    intro x hx tx y hy ty eq
    rcases List.mem_append.mp hx with left|left <;> rcases List.mem_append.mp hy with right|right
    · exact ih _ left tx _ right ty eq
    · obtain ⟨pc,cy,_⟩ := fresh y right ty
      exact False.elim ((Nat.ne_of_lt (old x left tx pc)) (eq.trans cy))
    · obtain ⟨pc,cy,_⟩ := fresh x left tx
      exact False.elim ((Nat.ne_of_lt (old y right ty pc)) (eq.symm.trans cy))
    · exact (fresh x left tx).2.2.trans (fresh y right ty).2.2.symm

theorem first_post (dec : Decoded z g cap i d) (init : Start q (d.json z g) root)
    (reach : Reach program root t) (other : q.header.m ≠ "FS")
    (mem : e ∈ (observed t q v).starts) :
    ∃ first, (observed t q v).first e.start.post.cycle = some first ∧
      first.start.post = e.start.post := by
  have reads {x} (m : x ∈ (observed t q v).starts) :
      x.start ∈ records {} 0 (visible t v.seat) := by
    obtain ⟨_,_,_,eq,_,rfl⟩ := (sections_iff _ _ _).mp ((starts_mem other).mp m)
    rw [eq];simp
  obtain ⟨_,_,_,_,_,_,_,data,_⟩ := current dec init reach other mem
  unfold Context.first
  cases found : List.find? _ _ with
  | none =>
    have impossible := List.find?_eq_none.mp found e mem
    simp at impossible
  | some first =>
    have m := List.mem_of_find?_eq_some found
    have eq := List.find?_some found
    exact ⟨first,rfl,unique init.1 (intact_origin dec init) reach data.seat _ (reads m) (valid other m)
      _ (reads mem) (valid other mem) (beq_iff_eq.mp eq)⟩

end Joint.ModuleSupport.Delta.StartRound
