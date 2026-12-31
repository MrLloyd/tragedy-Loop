import Protagonist.ModulePlacedReset

/-! 对所有可能成为放置日的日期同时归纳。各来源必须以原来的同批通知说明
    新日期的出现或缺席。无出口的末日和最后一步无须推测下一标签。 -/
namespace Joint.ModuleSupport.Delta
open Rule Rule.Machine Rule.Space Rule.Space.Safety Rule.Space.Cost
  Rule.Deal.Evidence Rule.Progress Rule.Round SlotRelation CastStage Rule.Event.Evidence
set_option maxRecDepth 26000
set_option maxHeartbeats 2000000

variable {j : Lean.Json} {root s t u : State} {a : String} {n : Normal} {l : Label}
  {ms : List Message} {rs : List Read}

def gotKey (s : State) (k : Nat) := V.n k ∈ Invariant.items s.now "keyDays"

def sameDates (s : State) (a : String) : Prop :=
  ∀ k ≤ daysN s, gotKey s k ↔ loopN s ≤ 2 ∧ announcedAt (records {} 0 (visible s a)) (loopN s) k

def keyUpdates (s t : State) (xs : List Read) : Prop :=
  ∀ k ≤ daysN s, gotKey t k ↔ gotKey s k ∨ (loopN s ≤ 2 ∧ announcedAt xs (loopN s) k)

def oneSource (root : State) (a : String) : Prop :=
  ∀ ⦃s t n l ms⦄, Reach program root s → ActualStep s t n l ms →
    n.node.point ∈ sourcesKey → keyUpdates s t (slice s a ms)

def laterSource (root : State) (a : String) : Prop :=
  ∀ ⦃s t u n l ms n' l' ms'⦄, Reach program root s → ActualStep s t n l ms →
    t.pc = pcAt "友好后段" → n.node.point ∈ [203,212,215,216,217] →
    ActualStep t u n' l' ms' → keyUpdates s u (slice s a ms ++ slice t a ms') ∧ loopN u = loopN s

theorem announced_append {x y c k} : announcedAt (x ++ y) c k ↔
    announcedAt x c k ∨ announcedAt y c k := by
  simp only [announcedAt,List.mem_append,or_and_right,exists_or]

theorem continue_dates (past : sameDates s a) (update : keyUpdates s t rs)
    (log : records {} 0 (visible t a) = records {} 0 (visible s a) ++ rs)
    (loops : loopN t = loopN s) (size : daysN t = daysN s) : sameDates t a := by
  intro k bound
  rw [size] at bound
  rw [update k bound,past k bound,log,loops,announced_append,and_or_left]

def phaseKeys (s : State) (a : String) (k : String) : Prop :=
  if k = "友好后段" then ∀ ⦃t n l ms⦄, ActualStep s t n l ms → sameDates t a
  else sameDates s a

theorem preserved_keys (init : Flow.beginGame program extra j = .ok root)
    (prev : Reach program root s) (act : ActualStep s t n l ms)
    (stable : stableField n.node "keyDays") (quiet : Tagged.allowed n.node.point "揭示" ≠ true) :
    keyUpdates s t (slice s a ms) := by
  obtain ⟨_,_,_,e⟩ := act.transit init prev
  intro k _
  have fixed : gotKey t k ↔ gotKey s k := by simp only [gotKey,Invariant.items,e.unchanged stable]
  rw [fixed]
  exact (or_iff_left (by rintro ⟨_,r,mem,key,_⟩;exact act.quiet init prev quiet mem key.1)).symm

theorem cleared_keys (init : Flow.beginGame program extra j = .ok root)
    (safe : Intact root) (auth : a ∈ who) (prev : Reach program root s)
    (act : ActualStep s t n l ms)
    (clear : resetKeys n.node) (quiet : Tagged.allowed n.node.point "揭示" ≠ true)
    (loops : loopN t = loopN s) : sameDates t a := by
  obtain ⟨_,_,_,e⟩ := act.transit init prev
  have k : n.node.key = "复原" := beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp clear).1).1
  intro d _
  constructor
  · intro h
    rw [gotKey,empty_dates act clear] at h;contradiction
  · rintro ⟨_,r,m,key,atLoop,_⟩
    rw [act.rows] at m
    have past := (List.mem_append.mp m).resolve_right (fun h => act.quiet init prev quiet h key.1)
    have less := early_reveal init safe prev auth e.pc (k ▸ (by decide : "复原" ∈ startKeys)) past key.1
    exact False.elim ((Nat.ne_of_lt less) (atLoop.trans loops))

theorem trace_dates (init : Flow.beginGame program extra j = .ok root)
    (safe : Intact root) (auth : a ∈ who)
    (one : oneSource root a) (two : laterSource root a)
    (reach : Reach program root t) {k} (pc : t.pc = pcAt k) (active : k ∉ offKeys) :
    phaseKeys t a k := by
  induction reach generalizing k with
  | initial =>
    have key := same_pc (pc.symm.trans (Finale.initial_control init).2)
    exact False.elim (active (key ▸ (by decide : "首队长" ∈ offKeys)))
  | @extend s t l prev edge ih =>
    obtain ⟨n,ms,act⟩ := advance_step edge
    obtain ⟨env,g,out,e⟩ := act.transit init prev
    have checked := List.all_eq_true.mp (List.all_eq_true.mp key_routes _ e.mem) (g,out) e.entry
    rw [e.jump pc] at checked
    have step := (Bool.and_eq_true_iff.mp checked).2
    simp only [Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',Bool.eq_false_iff,
      List.contains_iff_mem,bne_iff_ne,beq_iff_eq] at step
    have h := step.resolve_left active
    have loops : loopN t = loopN s := by simp only [loopN,Invariant.nat,e.unchanged h.1]
    rcases h.2 with ⟨clear,quiet⟩|⟨good,h⟩
    · have ready := cleared_keys init safe auth prev act clear quiet loops
      rw [phaseKeys]
      split
      · rename_i key
        have shape : program.nodes.all fun x => !resetKeys x || x.effect.exits.all fun p =>
            match target p.2 with
            | .jump dest => dest != "友好后段"
            | _ => true := by decide +kernel
        have check := List.all_eq_true.mp shape _ e.mem
        simp only [clear,Bool.not_true,Bool.false_or] at check
        have impossible := List.all_eq_true.mp check (g,out) e.entry
        rw [e.jump pc,key] at impossible
        contradiction
      · exact ready
    have old := ih e.pc (by simpa using good)
    rcases h with (⟨⟨atTail,before⟩,point⟩|⟨⟨wasTail,after⟩,pt⟩)|⟨⟨after,before⟩,source⟩
    · rw [phaseKeys,if_neg before] at old
      rw [phaseKeys,if_pos atTail]
      intro u n' l' ms' next
      obtain ⟨change,same⟩ := two prev act (atTail ▸ pc) point next
      exact continue_dates old change (by rw [next.rows,act.rows,List.append_assoc])
        same ((limit_fixed next.edge).2.trans (limit_fixed edge).2)
    · rw [phaseKeys,if_pos wasTail] at old
      rw [phaseKeys,if_neg after]
      exact old act
    · rw [phaseKeys,if_neg before] at old
      rw [phaseKeys,if_neg after]
      have advance : keyUpdates s t (slice s a ms) := by
        rcases source with point|⟨stable,quiet⟩
        · exact one prev act point
        · exact preserved_keys init prev act stable quiet
      exact continue_dates old advance (act.rows a) loops (limit_fixed edge).2

theorem dates_match (init : Flow.beginGame program extra j = .ok root)
    (safe : Intact root) (auth : a ∈ who)
    (one : oneSource root a) (two : laterSource root a) : MatchingKeys root a := by
  intro s prev pc
  have sync : sameDates s a := trace_dates init safe auth one two prev pc (by decide)
  exact sync (dayN s) (reachable_clock Invariant.installed_verify init prev).2.2.1

end Joint.ModuleSupport.Delta
