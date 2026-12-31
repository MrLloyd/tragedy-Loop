import Protagonist.PlotCharged

/-! 从逐原始步的盘差和来源接到原历史任意停点，同一选择和同一状态账贯穿全列。 -/
namespace Joint.Plot
open Rule Rule.Casting Rule.Deal Rule.Deal.Evidence Rule.Space Rule.Space.Cost
  Rule.Space.Safety Rule.Machine Rule.Progress
set_option maxRecDepth 20000
set_option maxHeartbeats 2400000

def commitDest : Rule.Space.Cost.Target → Bool
  | .jump j => posting.contains j
  | _ => false

theorem commit_graph : Round.program.nodes.all (fun n =>
    n.key != "任意提交" ||
      (stableField n "pendingAct" && n.effect.exits.all fun e => commitDest (target e.2))) =
    true := by decide +kernel

theorem booked {s t l n env g out d k} (e : Transit s t l n env g out)
    (full : Complete Round.program.schema (snapshot s))
    (pc : s.pc = pcAt "任意提交")
    (mark : s.now.lookup "pendingAct" = some (Source.stamp k d)) :
    Recorded (book t) k (loopN s) d := by
  have key := same_pc (e.pc.symm.trans pc)
  have shape := List.all_eq_true.mp commit_graph _ e.mem
  simp only [key,bne_self_eq_false,Bool.false_or,Bool.and_eq_true] at shape
  have dest : commitDest (target out) = true := List.all_eq_true.mp shape.2 (g,out) e.entry
  rcases Nat.lt_or_eq_of_le (e.loop_advance full).1 with inc|eq
  · exact Or.inl inc
  have ok : ¬ AtSome s early := mt (atSome_iff pc).mp (by decide)
  refine Or.inr ⟨eq,stage_kept e full eq ok,d,rfl,
    Or.inr ⟨?_,(e.unchanged shape.1).trans mark⟩⟩
  unfold commitDest at dest
  split at dest
  · rename_i j jump
    exact ⟨j,List.contains_iff_mem.mp dest,e.link jump⟩
  · contradiction

def StepSource (p : Choice) (seat : String) (s t : State) : Prop :=
  let old := extract (visible s seat)
  let cur := extract (visible t seat)
  cur = old ∨
    ∃ g k, cur = old ++ [g] ∧ g.prior.cycle = loopN s ∧ s.pc = pcAt "任意提交" ∧
      s.now.lookup "pendingAct" = some (Source.stamp k g.prior.day) ∧ Authorized p g k

theorem funds_step {c first s t l p seat}
    (verified : verify Round.program = .ok ())
    (init : Flow.beginGame Round.program Round.extra c = .ok first)
    (reach : Reach Round.program first s) (step : step Round.program s l = .ok t)
    (source : StepSource p seat s t)
    (old : Funds p (extract (visible s seat)) (book s)) :
    Funds p (extract (visible t seat)) (book t) := by
  have full := (Invariant.reachable_layout init reach).1
  obtain ⟨_,_,_,_,e⟩ := transit verified init reach step
  rcases source with same|⟨g,k,delta,loop,pc,marked,auth⟩
  · rw [same]
    exact old.frame (book_step e full)
  rw [delta]
  apply old.post auth _ _ (book_step e full)
  · rw [loop]
    exact book_fresh pc (by decide) (pending_unspent verified init reach pc marked)
  · rw [loop]
    exact booked e full pc marked

theorem funds_reached {c first t p seat}
    (verified : verify Round.program = .ok ())
    (init : Flow.beginGame Round.program Round.extra c = .ok first)
    (source : ∀ s u l, Reach Round.program first s → step Round.program s l = .ok u →
      StepSource p seat s u)
    (reach : Reach Round.program first t) :
    Funds p (extract (visible t seat)) (book t) := by
  induction reach with
  | initial =>
    have nil : visible first seat = [] := by simp [visible,(Finale.initial_control init).1]
    rw [nil]
    exact Funds.initial p (book first)
  | extend prev link ih =>
    exact funds_step verified init prev link (source _ _ _ prev link) ih

theorem path_of_replay {c first t p seat ls}
    (verified : verify Round.program = .ok ())
    (init : Flow.beginGame Round.program Round.extra c = .ok first)
    (source : ∀ s u l, Reach Round.program first s → step Round.program s l = .ok u →
      StepSource p seat s u)
    (run : replay Round.program first ls = .ok t) :
    ∃ es, Path p p.start (extract (visible t seat)) es :=
  (funds_reached verified init source (replay_reach run)).exists_path

end Joint.Plot
