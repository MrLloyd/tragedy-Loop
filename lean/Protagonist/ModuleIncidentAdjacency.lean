import Protagonist.ModuleIncidentPublic

/-! 301 玩家公告之后直至本步结束，只有首条记录可能是盘差。 -/
namespace Joint.ModuleSupport.Origin.Incident
open Rule Rule.Machine Rule.Space Rule.Space.Cost Rule.Space.Safety Rule.Progress Rule.Round
  Rule.Casting Rule.Deal Rule.Deal.Evidence Rule.Event.Evidence Delta CastStage SlotRelation
set_option maxRecDepth 24000
set_option maxHeartbeats 2700000
variable {j : Lean.Json} {root s t u x : State} {a : String} {n : Normal} {l : Label}
  {ms : List Message} {env : Row} {mid post : Snapshot} {raw wire : V}
  {old : List Message} {lib : Library} {snap : Snapshot} {pre tail middle late : List Read}
  {e : Section} {r : Read} {z : Seed} {g : Input} {d : Digits} {cap i : Nat}
  {q : Query} {v : Joint.View} {note key actor : String}

theorem no_event_receipt {ys : List Msg} {p : Panel} {i : Nat}
    (h : ys.filter Action.relevant = []) (mem : r ∈ records p i ys) :
    r.kind ≠ "事件" := by
  obtain ⟨_,m,_,rfl,rfl⟩ := (records_iff ..).mp mem
  intro k
  change m.1 = "事件" at k
  exact List.filter_eq_nil_iff.mp h m (List.mem_append.mpr (.inr List.mem_cons_self))
    (by rw [Action.relevant,k];rfl)

theorem cut_after {b : Read}
    (eq : pre ++ e.start :: tail = middle ++ b :: late) (kind : e.start.kind = "事件")
    (left : ∀ r ∈ middle, r.kind ≠ "事件") (right : ∀ r ∈ late, r.kind ≠ "事件") :
    tail = late := by
  induction middle generalizing pre with
  | nil =>
    cases pre with
    | nil => exact (List.cons.inj eq).2
    | cons p ps =>
      have h := (List.cons.inj eq).2
      exact False.elim (right e.start (by rw [← h]; simp) kind)
  | cons b bs ih =>
    cases pre with
    | nil => exact False.elim (left b List.mem_cons_self
        (by rw [← (List.cons.inj eq).1];exact kind))
    | cons p ps =>
      exact ih (List.cons.inj eq).2 (fun r mem => left r (List.mem_cons_of_mem _ mem))

theorem quiet_drop {j : Lean.Json}
    (init : Flow.beginGame program extra j = .ok root)
    (h : Announcement d root t a e s u n l ms env mid raw old post wire)
    (player : a ≠ "J") (rows : pre ++ e.start :: tail = slice s a ms) :
    ∀ r ∈ tail.tail, r.post = r.prior := by
  obtain ⟨m,inside,kind,_⟩ := original_event h.inside h.kind h.step
  obtain ⟨delta,ds,front,back,read,parsed,_,silent,_,eq⟩ :=
    event_layout inside kind h.step.decoded h.step.publish h.step.published
  have full := Action.published h.step.decoded h.step.publish h.step.published a |>.1
  obtain ⟨args,one⟩ := alone h player
  have split : col a ms = col a front ++ ("事件",args) :: (col a ds ++ col a back) := by
    rw [eq,col_append,col_append,col_append,one,List.append_assoc];rfl
  change (col a ms).filter Action.relevant = (col a old).filter Action.relevant at full
  rw [split,one,List.filter_append,List.filter_cons,List.filter_cons] at full
  have len := congrArg List.length full
  simp only [show Action.relevant ("事件",args) = true from rfl,if_true,List.filter_nil,
    List.length_append,List.length_cons,List.length_nil] at len
  change pre ++ e.start :: tail = records (Received s a) _ (col a ms) at rows
  rw [split,records_append,records] at rows
  have left : (col a front).filter Action.relevant = [] := List.length_eq_zero_iff.mp (by omega)
  have right : (col a ds ++ col a back).filter Action.relevant = [] :=
    List.length_eq_zero_iff.mp (by omega)
  have last := cut_after rows h.kind (fun _ r => no_event_receipt left r)
    (fun _ r => no_event_receipt right r)
  rw [last]
  rw [Source.actual_view h.step.node] at read
  obtain ⟨_,_,_,_,_,_,rfl⟩ := difference (Delta.current h.step init h.pre) read parsed
  unfold delivered
  split
  · intro r in_tail
    have mem := List.mem_of_mem_tail in_tail
    exact unchanged_read mem (no_panel (silent.col a) mem)
  simp only [col,project,List.filter_cons,List.contains_iff_mem.mpr h.seat,if_true,
    List.filter_nil,List.map_cons,List.map_nil,List.cons_append,List.nil_append,
    records,List.tail_cons]
  intro r mem
  exact unchanged_read mem (no_panel (silent.col a) mem)

theorem to_last {p q : Panel} {xs : List Read} (chain : Contiguous p xs q)
    (eq : ∀ x ∈ xs, x.post = x.prior) : q = p := by
  induction chain with
  | nil => rfl
  | @cons r _ xs _ ih =>
    exact (ih fun _ h => eq _ (List.mem_cons_of_mem _ h)).trans (eq r List.mem_cons_self)

theorem tail_chain {p q : Panel} {b : Read} {xs : List Read}
    (c : Contiguous p (b :: xs) q) : Contiguous b.post xs q := by cases c; assumption

theorem head_known (init : Start q (d.json z g) root) (dec : Decoded z g cap i d)
    (h : Announcement d root t v.seat e s u n l ms env mid raw old post wire)
    (player : v.seat ≠ "J") (rows : pre ++ e.start :: tail = slice s v.seat ms)
    (same : e.start.post = e.start.prior)
    (line : d.ordered.lookup e.date = some (e.code,note,key,actor))
    (mc : z.m = "MC") (yes : e.announced = true) :
    match tail.head? with
    | some r => r.post.meter = e.start.prior.meter + gain actor key
    | none => gain actor key = 0 := by
  have val := mc_meter init dec h line mc yes
  have hop : Hop v.seat s u (pre ++ e.start :: tail) :=
    ⟨n,l,ms,h.norm,h.legal,h.edge,h.sent,rows⟩
  have c := hop.chain.cut.2
  have silent := quiet_drop init.1 h player rows
  cases tail with
  | nil => rw [to_last c (by simp),same] at val; exact Nat.add_left_cancel val.symm
  | cons b bs =>
    change b.post.meter = _
    rw [← to_last (tail_chain c) silent];exact val

end Joint.ModuleSupport.Origin.Incident
