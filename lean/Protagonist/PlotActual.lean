import Protagonist.PlotReplaySync

/-! 同一原始制作和同一成功历史。每次 F4 实报的公开增密都来自该步真实变化。
    在 FS 第五阶段它既唯一又有授权，原始控制和用次账逐步承接，不另选可解释的来源。 -/
namespace Joint.Plot
open Rule Rule.Machine Rule.Deal Rule.Ledger Rule.Space.Cost
  Joint.ModuleSupport.Delta
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000

theorem batch_distinct (i prev next) : ((batch i prev next).map Gain.area).Nodup := by
  unfold batch
  split
  · rw [List.map_filterMap]
    have choose : (fun z => (offered i prev next z).map Gain.area) =
        Option.guard (fun z => decide (prev.amount z < next.amount z) = true) := by
      funext z
      by_cases h : prev.amount z < next.amount z <;> simp [Option.guard,offered,h]
    rw [choose,List.filterMap_eq_filter]
    exact List.filter_sublist.nodup (by decide)
  · exact List.nodup_nil

theorem batch_real {i prev next g} (mem : g ∈ batch i prev next) :
    g.prior = prev ∧ prev.phase = "5" ∧ g.area ∈ boardNames ∧
      prev.amount g.area < next.amount g.area := by
  unfold batch at mem
  split at mem
  · rename_i stage
    obtain ⟨z,m,ok⟩ := List.mem_filterMap.mp mem
    unfold offered at ok
    split at ok
    · rename_i more
      cases ok
      rw [show Make.boards = boardNames by decide] at m
      exact ⟨rfl,eq_of_beq stage,m,more⟩
    · contradiction
  · contradiction

variable {j : Lean.Json} {first s t : State} {l : Label} {a : String} {p : Choice}

theorem Aligned.rise {prev next i g}
    (old : Aligned p s.now prev) (new : Aligned p t.now next)
    (left : Rule.Ledger.Ready s.now) (right : Rule.Ledger.Ready t.now)
    (mem : g ∈ batch i prev next) : Rises s t g.area := by
  obtain ⟨_,_,board,more⟩ := batch_real mem
  obtain ⟨xs,read,_⟩ := left
  obtain ⟨ys,write,_⟩ := right
  rw [old.amount _ board _ read,new.amount _ board _ write] at more
  exact ⟨_,_,read,write,more⟩

theorem step_actual
    (verified : verify Round.program = .ok ())
    (init : Flow.beginGame Round.program Round.extra j = .ok first)
    (safe : Intact first) (seat : a ∈ who)
    (land : FirstLand p first)
    (fs : FSCore s.now)
    (roles : ∀ u, Reach Round.program first u → u.pc = pcAt "五任意" →
      AssignmentAt p (Rule.Progress.view 0 u))
    (reach : Reach Round.program first s) (edge : step Round.program s l = .ok t) :
    StepSource p a s t := by
  have old := Aligned.reachable init safe seat land reach
  obtain ⟨new,i,delta⟩ := old.after init reach edge safe seat
  cases rows : batch i (archive s a).publicState (archive t a).publicState with
  | nil =>
    rw [rows,List.append_nil] at delta
    exact Or.inl delta
  | cons g tail =>
    have mem : g ∈ batch i (archive s a).publicState (archive t a).publicState :=
      rows.symm ▸ (List.mem_cons_self ..)
    obtain ⟨prior,stage,board,_⟩ := batch_real mem
    have phase : fifthPhase s := by rw [fifthPhase,old.clock.2.2,stage]
    have left := reachable_stock init reach
    have right := reachable_stock init (Reach.extend reach edge)
    have rise := old.rise new left right mem
    have single : tail = [] := by
      have apart := batch_distinct i (archive s a).publicState (archive t a).publicState
      rw [rows,List.map_cons,List.nodup_cons] at apart
      cases tail with
      | nil => rfl
      | cons y ys =>
        have other : y ∈ batch i (archive s a).publicState (archive t a).publicState := by
          rw [rows]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        have same := rise.unique (old.rise new left right other) verified init reach edge fs phase
          old.clock.2.1 board (batch_real other).2.2.1
        exact False.elim (apart.1 (same.symm ▸ List.mem_map_of_mem (f:=Gain.area)
          (List.mem_cons_self (a:=y) (l:=ys))))
    have pc := rise.exclusive verified init reach edge fs phase board
    rw [rows,single] at delta
    apply rise.source verified init reach edge pc fs.1 _ phase _ _ roles delta
    · rw [prior]; exact old.clock.2.1
    · rw [prior,Rule.Progress.loopN,Invariant.nat,old.clock.1]
    · rw [prior]; exact old.sites verified init reach pc

theorem path_of_actual {ls}
    (verified : verify Round.program = .ok ())
    (init : Flow.beginGame Round.program Round.extra j = .ok first)
    (safe : Intact first) (seat : a ∈ who)
    (land : ∀ z ∈ boardNames, first.now.lookup "extra.territory" = some (.just (.key "区域" z)) →
      p.territory = some z)
    (fs : ∀ s, Reach Round.program first s → FSCore s.now)
    (roles : ∀ u, Reach Round.program first u → u.pc = pcAt "五任意" →
      AssignmentAt p (Rule.Progress.view 0 u))
    (run : replay Round.program first ls = .ok t) :
    ∃ es, Path p p.start (extract (visible t a)) es := by
  have installed : FirstLand p first := by
    unfold FirstLand
    rw [landCopied init]
    exact land
  exact path_of_replay verified init
    (fun s _ _ reach edge => step_actual verified init safe seat installed (fs s reach) roles reach edge)
    run

end Joint.Plot
