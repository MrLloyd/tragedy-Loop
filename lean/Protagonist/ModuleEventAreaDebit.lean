import Protagonist.ModuleEventAffected

namespace Joint.ModuleSupport.Origin.Track
open Rule Rule.Agree Rule.Space.Cost Rule.Space.Safety Rule.Machine
  Rule.Deal Rule.Deal.Evidence SlotRelation CastStage Real Rule.Source Rule.Progress
open Rule.Casting hiding card
set_option maxRecDepth 26000
set_option maxHeartbeats 2400000

variable {q : Query} {r : Seed} {g : Input} {d : Digits} {cap i : Nat}
    {root s u t : State} {n sel : Normal} {l lbl : Label} {ms : List Message}
    {env en : Row} {mid post : Snapshot} {raw wire : V} {old : List Message}
    {lib : Library} {snap : Snapshot} {out input : V} {a k : String}
    {gate : E} {dest : Machine.Exit}

/-! 区域请求先按目标计数，再把替死的余量交给从者。
    即使来源相同或过滤后为空，也以冻结袋的重数为准。 -/
open Rule.Death Delta
variable {b : FrozenInput} {ps : List V} {amount : Nat} {p p' : Panel} {read : Read}

theorem aligned_debit (safe : Defenses r g d p b)
    (settle : SettledBatch b ps amount read.prior read.post)
    (live : k ∈ read.prior.living) (active : k ∈ p.living)
    (aligned : ∀ x, read.prior.live x = p.live x ∧ read.prior.zone x = p.zone x)
    (imm : immuneAt r g d read.prior k = immuneAt r g d p k)
    (count : read.prior.count k "护" = p.count k "护") :
    debitMatches read k (immuneAt r g d read.prior k) (hits (.just (cardV k)) b.requests) = true := by
  have once := safe.count active
  have paid := settle.paid k live
  rw [once,Nat.one_mul,inflicted,FrozenInput.damage,safe.immune _ active,safe.guards _ active] at paid
  have newDeath := settle.died k live
  rw [and_iff_right (List.count_pos_iff.mp (by rw [once];decide)),kills,inflicted,FrozenInput.damage,
      safe.immune _ active,safe.guards _ active] at newDeath
  rw [debitMatches,imm]
  generalize pair : mitigated (immuneAt r g d p k) (read.prior.count k "护") (hits (.just (cardV k)) b.requests) = outcome
  obtain ⟨debit,harm⟩ := outcome
  simp only
  by_cases same : k = "从者"
  · rw [if_pos (beq_iff_eq.mpr same)]
    cases immune : immuneAt r g d p k
    · simp
    · have ok : k ∉ read.post.dead := by rw [newDeath];simp [immune,mitigated_eq]
      simpa [ok] using (show read.post.count k "护" = read.prior.count k "护" from by
        simpa [immune,mitigated_eq] using paid)
  have co (member : cardV k ∈ ps) :
      read.prior.live "从者" = true ∧ read.prior.zone k = read.prior.zone "从者" := by
    obtain ⟨u,z,eq,person,servant⟩ := settle.near _ member
    have eq : k = u := (V.key.inj eq).2
    subst u
    obtain ⟨here,zone⟩ := (safe.exact _ _).mp servant
    rw [(aligned _).1,(aligned _).2,(aligned _).2]
    exact ⟨(panel_active _ _).mp here,((safe.exact _ _).mp person).2.trans zone.symm⟩
  rw [if_neg (by simp [same])]
  rw [count] at paid pair ⊢
  simp only [extraAt,show (k == "从者") = false by simp [same],Bool.false_eq_true,
    ↓reduceIte,Nat.add_zero] at newDeath paid
  rw [pair] at paid newDeath
  refine Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr paid,?_⟩
  split
  · rename_i died
    exact (Bool.and_eq_true_iff.mp (newDeath.mp (List.contains_iff_mem.mp died))).2
  · rename_i alive
    by_cases can : cardV k ∈ ps
    · obtain ⟨x,y⟩ := co can
      simp [x,y,same]
    · rw [List.contains_iff_mem,newDeath] at alive
      simp [can] at alive
      simp [alive]

theorem Before.aligned (before : Before root s t sel lbl en gate dest)
    (dec : Decoded r g cap i d) (init : Start q (d.json r g) root) (seat : a ∈ who)
    (moves : t.now.lookup "moves" = some (.many .seq locT [])) :
    ∀ x, (Received t a).live x = (Received s a).live x ∧
      (Received t a).zone x = (Received s a).zone x := by
  have first := before.board dec init seat
  have middle := Delta.Sites.reachable init.1 (.extend before.prev before.actual.raw)
    seat (Delta.intact_origin dec init)
  intro x
  have zones : (Received t a).places.lookup x = (Received s a).places.lookup x := by
    apply Option.ext
    intro z
    change (Received t a).places.lookup x = some z ↔ (Received s a).places.lookup x = some z
    rw [middle.places,first.sites.places,Plot.ShownAt,Plot.ShownAt,first.shown,Plot.shown,
      Invariant.items,Invariant.items,Invariant.items,before.no_partial moves,
      before.unchanged "loc" (by decide)]
    rfl
  have gone : (Received t a).dead.contains x = (Received s a).dead.contains x := by
    apply Bool.eq_iff_iff.mpr
    rw [List.contains_iff_mem,List.contains_iff_mem,middle.dead,first.sites.dead,Invariant.items,
      Invariant.items,before.unchanged "dead" (by decide)]
  simp only [Panel.live,Panel.zone,zones,gone,and_self]

end Joint.ModuleSupport.Origin.Track
