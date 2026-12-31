import Protagonist.ModuleEventLater
import Protagonist.ModuleEventAffected
import Protagonist.ModuleEventPhysical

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


/-! 事件段内定位一条实物下降或新死的正式提交。未收到盘面时，
    用稀疏正格唯一性排除同盘内假下降。 -/
open Delta
variable {j : Lean.Json} {p p' : Panel} {e : Section} {row : Read} {v : Joint.View}
    {kind : String} {m : Nat}

theorem counter_card (init : Flow.beginGame Round.program Round.extra j = .ok root)
    (reach : Reach Round.program root t) (sync : Supplies t.now p)
    (mem : ((k,kind),m) ∈ p.counters) (other : kind ≠ "密") :
    k ∈ characterNames ∧ k ∉ boardNames ∧ p.count k kind = m := by
  obtain ⟨xs,look,good⟩ := Ledger.reachable_stock init reach
  have pos := (counters_perm good sync look).mem_iff.mpr mem
  have dom := (good.domain _ pos).2.2
  obtain ⟨x,hit,eq⟩ := List.mem_filterMap.mp (dom.resolve_right (fun h => other h.2.1))
  obtain ⟨y,name,rfl⟩ := (Ledger.reachable_roster init reach).listed _ hit
  have same : some (V.key "位置" y) = some (V.key "位置" k) := eq
  cases same
  exact ⟨name,(by decide : ∀ x ∈ characterNames, x ∉ boardNames) k name,
    (sync.positive.1.lookup _ _ |>.mp mem).2⟩

theorem positive_any (p : Panel) (h : Positive p) (xs : List Msg) :
    Positive (xs.foldl Panel.step p) := by
  induction xs generalizing p with
  | nil => exact h
  | cons x xs ih =>
    rw [List.foldl_cons];apply ih
    unfold Panel.step;split
    · exact h.all _
    · exact h

theorem read_shape (init : Start q (d.json r g) root) (dec : Decoded r g cap i d)
    (reach : Reach Round.program root t) (mem : e ∈ (observed t q v).events)
    (inside : row ∈ e.body) : Positive row.prior ∧ (row.kind ≠ "盘面" → row.post = row.prior) := by
  obtain ⟨s,u,n,l,ms,pre,act,hit,_,seat,_⟩ := Incident.rewind init dec reach mem inside
  obtain ⟨_,_,_,_,rfl⟩ := (records_iff _ _ _ _).mp hit
  exact ⟨positive_any _ (Supplies.reachable init.1 pre seat (intact_origin dec init)).positive _,
    fun no => if_neg (fun eq => no (beq_iff_eq.mp eq))⟩

def Debited (row : Read) (k kind : String) :=
  ∃ m, ((k,kind),m) ∈ row.prior.counters ∧ row.post.count k kind < m

theorem debit_kind (init : Start q (d.json r g) root) (dec : Decoded r g cap i d)
    (reach : Reach Round.program root t) (mem : e ∈ (observed t q v).events)
    (inside : row ∈ e.body) (loss : Debited row k kind) : row.kind = "盘面" := by
  apply Classical.byContradiction
  intro no
  obtain ⟨m,pos,cost⟩ := loss
  obtain ⟨good,still⟩ := read_shape init dec reach mem inside
  rw [still no,Panel.count,(good.1.lookup _ _ |>.mp pos).2] at cost
  exact (Nat.lt_irrefl _ cost)

theorem batch_kind (init : Start q (d.json r g) root) (dec : Decoded r g cap i d)
    (reach : Reach Round.program root t) (mem : e ∈ (observed t q v).events)
    (hit : InBatch e row) : row.kind = "盘面" := by
  have x := hit.2
  simp only [Read.spent,Read.hasDeath,Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true,
    beq_iff_eq,decide_eq_true_eq] at x
  rcases x with ⟨k,pos,dead⟩|⟨⟨⟨k,kind⟩,m⟩,pos,rfl,cost⟩
  · apply Classical.byContradiction
    intro no
    rw [(read_shape init dec reach mem hit.1).2 no] at pos
    simp [pos] at dead
  exact debit_kind init dec reach mem hit.1 (k:=k) (kind:="护") ⟨m,pos,cost⟩

def onlyBatch (n : Node) := !Incident.points.contains n.point || n.point == 311 || n.point == 42 ||
    (!((n.effect.pre ++ n.effect.patch).map Prod.fst).contains "dead" &&
      (!posts n || n.point == 312 || n.point == 317))

theorem only_batch : Round.program.nodes.all onlyBatch = true := by decide +kernel

theorem except_batch (init : Flow.beginGame Round.program Round.extra j = .ok root)
    (reach : Reach Round.program root t) (act : ActualStep t u n l ms)
    (inside : n.node.point ∈ Incident.points) (no : n.node.point ≠ 311) :
    Invariant.items u.now "dead" ⊆ Invariant.items t.now "dead" ∧
      (u.now.lookup "tokens" = t.now.lookup "tokens" ∨
        (n.node.point = 312 ∨ n.node.point = 317) ∧ posts n.node = true) := by
  by_cases hero : n.node.point = 42
  · have same := hero_impact init reach act hero
    exact ⟨same.2,.inl same.1⟩
  obtain ⟨_,_,_,tr⟩ := act.transit init reach
  have checked := List.all_eq_true.mp only_batch _ tr.mem
  simp only [onlyBatch,List.contains_iff_mem.mpr inside,Bool.not_true,Bool.false_or,Bool.or_eq_true,
    beq_iff_eq,no,hero,false_or,Bool.and_eq_true] at checked
  refine ⟨?_,?_⟩
  · rw [Invariant.items,Invariant.items,kept_field act.ran checked.1]
    exact List.Subset.refl _
  · cases charge : posts n.node
    · exact .inl (kept_field act.ran (by change (!posts n.node) = true;rw [charge];rfl))
    · exact .inr ⟨by simpa [charge] using checked.2,rfl⟩

theorem debit_point (init : Flow.beginGame Round.program Round.extra j = .ok root)
    (reach : Reach Round.program root t) (act : ActualStep t u n l ms)
    (inside : n.node.point ∈ Incident.points) (no : n.node.point ≠ 311)
    (pre : Supplies t.now row.prior) (afterP : Supplies u.now row.post)
    (loss : Debited row k kind) (other : kind ≠ "密") :
    (n.node.point = 312 ∨ n.node.point = 317) ∧
      ∃ (pool : Ledger.Pool), ∃ snap env, OnDebit root t n.node.point snap env (Ledger.cells pool.minus) ∧
        0 < Ledger.measure (k,kind) pool.minus ∧
        row.post.count k kind = row.prior.count k kind - Ledger.measure (k,kind) pool.minus +
          Ledger.measure (k,kind) pool.plus := by
  obtain ⟨m,pos,cost⟩ := loss
  obtain ⟨_,off,before⟩ := counter_card init reach pre pos other
  rcases (except_batch init reach act inside no).2 with same|⟨pt,yes⟩
  · obtain ⟨_,read,_⟩ := Ledger.reachable_stock init reach
    rw [afterP.count _ _ _ (same.trans read),← pre.count _ _ _ read,before] at cost
    exact False.elim (Nat.lt_irrefl _ cost)
  obtain ⟨_,_,_,_,_,_,h⟩ := from_step init reach act.norm act.lab act.sent
  obtain ⟨prior,slot,pool,snap,env,input,data⟩ := from_debit init reach act h pt yes
  have net := stock_flow h act.ran slot prior input pre afterP k kind off
  exact ⟨pt,pool,snap,env,data,by omega,net⟩

theorem paid311 (init : Start q (d.json r g) root) (dec : Decoded r g cap i d)
    (reach : Reach Round.program root t) (mem : e ∈ (observed t q v).events)
    (hit : InBatch e row) :
    ∃ s u n l ms, Reach Round.program root s ∧ ActualStep s u n l ms ∧
      row.prior = Received s v.seat ∧ row.post = Received u v.seat ∧ n.node.point = 311 ∧
      Incident.Frame d root v.seat e s n := by
  obtain ⟨s,u,n,l,ms,prev,act,pre,afterP,inside,f⟩ :=
    Incident.from_body init dec reach mem hit.1 (batch_kind init dec reach mem hit)
  refine ⟨s,u,n,l,ms,prev,act,pre,afterP,?_,f⟩
  apply Classical.byContradiction
  intro no
  obtain ⟨_,_,_,_,_,_,_,_,_,seat,_⟩ := Incident.rewind init dec reach mem hit.1
  have safe := intact_origin dec init
  have x := hit.2
  simp only [Read.spent,Read.hasDeath,Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true,
    beq_iff_eq,decide_eq_true_eq] at x
  rcases x with ⟨k,pos,dead⟩|⟨⟨⟨k,kind⟩,m⟩,pos,rfl,cost⟩
  · rw [afterP,(Sites.reachable init.1 (.extend prev act.edge) seat safe).dead] at pos
    have old := (Sites.reachable init.1 prev seat safe).dead k |>.mpr
      ((except_batch init.1 prev act inside no).1 pos)
    simp [pre,old] at dead
  · obtain ⟨_,_,_,_,debit,paid,_⟩ := debit_point (row:=row) (kind:="护") (k:=k) init.1 prev act
      inside no (pre.symm ▸ Supplies.reachable init.1 prev seat safe)
      (afterP.symm ▸ Supplies.reachable init.1 (.extend prev act.edge) seat safe)
      ⟨m,pos,cost⟩ (by decide)
    exact (Nat.ne_of_gt paid) (debit.panic k)

end Joint.ModuleSupport.Origin.Track
