import Protagonist.ModuleEventSettled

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

/-! 对任意实际出现的死亡或护卫减少，反推同一持卡者在冻结点不免疫。
    先找出真实受影响者，再回读展示盘，不从更新后的身份推断原请求。 -/
open Rule.Death Delta
variable {b : FrozenInput} {ps : List V} {amount : Nat} {p p' : Panel} {read : Read}

theorem origin_hit (settle : SettledBatch b ps amount p p') (live : k ∈ p.living)
    (hit : k ∈ p'.dead ∨ p'.count k "护" < p.count k "护") :
    k ∈ b.places.map Prod.fst ∧ b.immune.contains (cardV k) = false := by
  rcases hit with died|cost
  · obtain ⟨whereAt,loss⟩ := (settle.died _ live).mp died
    refine ⟨whereAt,?_⟩
    cases imm : b.immune.contains (cardV k)
    · rfl
    simp [kills,inflicted,FrozenInput.damage,List.contains_iff_mem.mp imm,mitigated_eq] at loss
  · rw [settle.paid _ live] at cost
    constructor
    · apply Classical.byContradiction
      intro absent
      rw [List.count_eq_zero_of_not_mem absent,Nat.zero_mul,Nat.sub_zero] at cost
      exact (Nat.lt_irrefl _ cost)
    · cases imm : b.immune.contains (cardV k)
      · rfl
      simp [inflicted,FrozenInput.damage,List.contains_iff_mem.mp imm,mitigated_eq] at cost

theorem Defenses.back (safe : Defenses r g d p b) (mem : k ∈ b.places.map Prod.fst) :
    k ∈ p.living := by
  obtain ⟨⟨_,z⟩,pos,rfl⟩ := List.mem_map.mp mem
  exact ((safe.exact _ z).mp pos).1

theorem affected_from_batch (dec : Decoded r g cap i d) (init : Start q (d.json r g) root)
    (seat : a ∈ Delta.who) (before : Before root s t sel lbl en gate dest)
    (pre : read.prior = Received t a) (post : read.post = Received u a)
    (safe : Defenses r g d (Received s a) b)
    (settle : SettledBatch b ps amount (Received t a) (Received u a))
    (k : String) (actual : Affected read k) :
    let sc := exactScope r g d
    Origins.At sc k (fun x => !sc.immune read.prior k (sc.current read.prior k x)) := by
  dsimp only
  rw [pre]
  rw [Affected,pre,post] at actual
  obtain ⟨member,lost⟩ := origin_hit settle actual.1 actual.2
  have orig := safe.back member
  have named := ((before.board dec init seat).sites.listed dec init before.prev).active orig
  rw [Origins.at_slot (Real.cast dec init) named]
  change (!immuneAt r g d (Received t a) k) = true
  rw [before.same_immune dec init seat orig actual.1,← safe.immune _ orig,lost]
  rfl

theorem real_affected (dec : Decoded r g cap i d) (init : Start q (d.json r g) root)
    (seat : a ∈ Delta.who) (reach : Reach Round.program root t)
    (act : ActualStep t u n l ms) (pt : n.node.point = 311)
    (pre : read.prior = Received t a) (post : read.post = Received u a) :
    let sc := exactScope r g d
    ∀ k, Affected read k →
      Origins.At sc k (fun x => !sc.immune read.prior k (sc.current read.prior k x)) := by
  obtain ⟨_,_,_,tr⟩ := act.transit init.1 reach
  obtain ⟨_,_,_,_,_,_,before⟩ := previous init.1 reach tr.pc tr.mem pt
  obtain ⟨_,_,_,safe,_,settle⟩ := settled_batch dec init seat before act pt
  exact affected_from_batch dec init seat before pre post safe settle

end Joint.ModuleSupport.Origin.Track
