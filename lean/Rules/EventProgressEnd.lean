import Rules.EventProgressApply
import Rules.AgreeExit
import Rules.FinaleRound

namespace Rule.Event.Evidence
open Casting Space.Cost Space.Safety Machine

set_option maxRecDepth 20000
set_option maxHeartbeats 1100000

def SafeAt (s : State) : Visit → Prop
  | .outside => True
  | .stage i => Loaded s i
  | .commit i | .pending i => Loaded s (i+1) ∧ Closed s i
  | .overflow => False

theorem carry {s u n l i kind} (exec : execute Round.program s n l = .ok u)
    (old : SafeAt s kind) (same : fuel kind = some i)
    (fixed : frame n.node "eventTracks" = true) : Loaded u i := by
  have load : Loaded s i := by
    cases kind <;> cases same <;> first | exact old | exact old.1
  obtain ⟨xs,read,h⟩ := load
  have noWrite : "eventTracks" ∉ (n.node.effect.pre ++ n.node.effect.patch).map Prod.fst := by
    simpa [frame] using fixed
  exact ⟨_,(untouched exec noWrite).trans read,h⟩

private theorem go_to {lib s env tail fromKey toKey}
    (land : Machine.transfer lib s env tail (Flow.jump fromKey) = .ok (pcAt toKey)) :
    fromKey = toKey := by cases land; rfl

theorem last_blocked {s n l u}
    (exec : execute Round.program s n l = .ok u)
    (member : n.node ∈ Round.program.nodes)
    (key : n.node.key = address "七返回" 5)
    (closed : Closed s 5) (pc : u.pc = pcAt (address "七续" 5)) : False := by
  have row : n.node ∈ atKey Round.program (address "七返回" 5) :=
    List.mem_filter.mpr ⟨member,beq_iff_eq.mpr key⟩
  rw [last_row.1,List.mem_singleton] at row
  have look : (restrict Round.program.schema 314 (snapshot s)).now.lookup "tailSegments" =
      some (.many .seq Casting.textT []) := by
    rw [restrict,visible_lookup tail_granted]
    exact closed (by decide)
  obtain ⟨r,g,out,_,mem,ok,land⟩ := Agree.taken_exit exec
  rw [row] at mem ok land
  rw [pc] at land
  simp only [returning,Flow.std,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
  rcases mem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have noMore := Bound.more_false Round.program.library (r ++ n.env) look
    cases Except.ok.inj (ok.symm.trans noMore)
  all_goals
    have eq := go_to land
    exact (by decide : _ ≠ _) eq

private theorem member_lookup {k val} {r : List (String × Visit)} (h : r.lookup k = some val) :
    (k,val) ∈ r := by
  induction r with
  | nil => contradiction
  | cons a as ih =>
    obtain ⟨x,y⟩ := a
    by_cases test : k = x
    · subst x; simp at h; simp [h]
    · simp only [List.lookup_cons,show (k == x) = false by simp [test]] at h
      exact List.mem_cons_of_mem _ (ih h)

theorem overflow_key {key} (bad : visit key = .overflow) :
    key = address "七续" 5 := by
  have unique : ∀ k v, (k,v) ∈ (("七虚位",Visit.stage 0)::
      (List.range stageCount).flatMap positions) → v = .overflow → k = address "七续" 5 := by
    have chk : (("七虚位",Visit.stage 0)::(List.range stageCount).flatMap positions).all
        (fun p => p.2 != .overflow || p.1 == address "七续" 5) = true := by decide +kernel
    intro k v m h
    have := List.all_eq_true.mp chk (k,v) m
    simpa [h] using this
  unfold visit at bad
  generalize look : List.lookup key _ = v at bad
  cases v with
  | none => contradiction
  | some v =>
    apply unique key v _ bad
    exact member_lookup look

theorem step_safe {s n l u k}
    (exec : execute Round.program s n l = .ok u)
    (member : n.node ∈ Round.program.nodes)
    (old : SafeAt s (visit n.node.key)) (pc : u.pc = pcAt k) :
    SafeAt u (visit k) := by
  obtain ⟨g,out,env,hit,land⟩ := exit_used exec
  rw [pc] at land
  have valid := arc_source member hit land
  cases dst : visit k with
  | outside => exact True.intro
  | stage i =>
    rw [dst] at valid
    simp only [sourceOK,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at valid
    rcases valid with ⟨rfl,start⟩|⟨eq,fix⟩
    · exact opening_budget exec member start
    · exact carry exec old eq fix
  | commit i =>
    rw [dst] at valid
    simp only [sourceOK,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at valid
    rw [valid.2,(visits i valid.1).1] at old
    exact advance_budget exec member valid.2 valid.1 old
  | pending i =>
    rw [dst] at valid
    simp only [sourceOK,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at valid
    obtain ⟨⟨start,tracks⟩,tail⟩ := valid
    have load : Loaded s (i+1) ∧ Closed s i := by
      rcases start with eq|eq <;> rw [eq] at old <;> exact old
    refine ⟨carry (kind := .pending i) exec load rfl tracks,?_⟩
    intro last
    exact (untouched exec (k := "tailSegments") (by simpa [frame] using tail)).trans
      (load.2 last)
  | overflow =>
    rw [dst] at valid
    have k' := overflow_key dst
    subst k
    have prev : n.node.key = address "七返回" 5 := beq_iff_eq.mp valid
    rw [prev,last_row.2.1] at old
    exact last_blocked exec member prev old.2 pc

theorem reachable_bound {c first s}
    (init : Flow.beginGame Round.program Round.extra c = .ok first)
    (reachable : Reach Round.program first s) :
    ∀ k, s.pc = pcAt k → SafeAt s (visit k) := by
  induction reachable with
  | initial =>
    intro k pc
    rw [(Finale.initial_control init).2] at pc
    cases pc
    exact True.intro
  | @extend s t l prev edge ih =>
    intro next p
    obtain ⟨n,norm,_,exec⟩ := edge_iff.mp edge
    obtain ⟨f,source,member,eq,_,_⟩ := normalized_offer norm
    refine step_safe exec member ?_ p
    obtain ⟨_,tape⟩ := Invariant.reachable_layout init prev
    rcases tape_plain Finale.round_flat tape with ⟨key,here⟩|⟨_,_,finish⟩
    · rw [here] at source
      unfold pcAt at source
      have name := Control.Work.run.inj (Control.Cursor.live.inj source).1
      rw [eq,← name]
      exact ih key here
    · rw [finish] at source
      contradiction

theorem unreachable_last {c first s}
    (init : Flow.beginGame Round.program Round.extra c = .ok first)
    (reachable : Reach Round.program first s)
    (pc : s.pc = pcAt (address "七续" 5)) : False := by
  have h := reachable_bound init reachable _ pc
  rw [last_row.2.2] at h
  exact h

end Rule.Event.Evidence
