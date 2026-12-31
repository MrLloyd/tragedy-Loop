import Protagonist.ModuleEventRemoval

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

/-! 311 的死亡联合和耗护用同一份预写前环境求值。把重复护卫扣项
    接到正式收支式和 F4 盘面，恢复实物每一格。 -/
open Rule.Death Rule.Ledger
variable {b : FrozenInput} {ps ds gs : List V} {amount : Nat} {hero : V}
  {xs : List String} {p p' : Panel}

def costNode (n : Node) := n.point != 311 ||
    (containsWrite n.effect.pre "removes" ((f "removes").cat Event.spent) &&
     prior n "tokens" && prior n "adds" &&
     Source.has n "tokens" (Casting.expr "G3.收支"))

theorem cost_nodes : Round.program.nodes.all costNode = true := by decide +kernel

theorem charges_read (h : FromStep t n l ms env mid raw old post wire)
    (full : Complete Round.program.schema (snapshot t))
    (pt : n.node.point = 311)
    (paid : eval Round.program.library (Source.view (snapshot t)) env Event.spent =
      .ok (Ledger.cells (charges xs))) :
    ∃ old minus plus,
      Ledger.Reads (Source.view mid) ⟨old,minus ++ charges xs,plus⟩ ∧
      t.now.lookup "tokens" = some (Ledger.cells old) ∧
      t.now.lookup "adds" = some (Ledger.cells plus) ∧
      t.now.lookup "removes" = some (Ledger.cells minus) := by
  have checked := List.all_eq_true.mp cost_nodes _ h.node
  simp only [costNode,pt,bne_self_eq_false,Bool.false_or,Bool.and_eq_true] at checked
  obtain ⟨⟨⟨rm,tok⟩,ad⟩,_⟩ := checked
  obtain ⟨old,seen⟩ := Ledger.load full tokenAccess.1
  obtain ⟨plus,ap⟩ := Ledger.load full tokenAccess.2.1
  obtain ⟨minus,rem⟩ := Ledger.load full tokenAccess.2.2
  obtain ⟨_,charge,stored⟩ := h.pre_read rm
  rw [E.cat,eval_at_bin _ (field_now rem) paid] at charge
  cases charge
  rw [Source.view,restrict,visible_lookup tokenAccess.1] at seen
  rw [Source.view,restrict,visible_lookup tokenAccess.2.1] at ap
  rw [Source.view,restrict,visible_lookup tokenAccess.2.2] at rem
  refine ⟨old,minus,plus,⟨(visible_lookup tokenAccess.1 _).trans ((h.frame tok).trans seen),?_,
    (visible_lookup tokenAccess.2.1 _).trans ((h.frame ad).trans ap)⟩,seen,ap,rem⟩
  rw [Source.view,restrict,visible_lookup tokenAccess.2.2,stored]
  simp [Ledger.cells,V.pack,arrange]

theorem guard_balance (dec : Decoded r g cap i d) (init : Start q (d.json r g) root)
    (before : Before root s t sel lbl en gate dest)
    (h : FromStep t n l ms env mid raw old post wire) (pt : n.node.point = 311)
    (run : execute Round.program t n l = .ok u)
    (pre : Delta.Supplies t.now p) (afterP : Delta.Supplies u.now p')
    (paid : eval Round.program.library (Source.view (snapshot t)) env Event.spent =
      .ok (Ledger.cells (charges xs))) :
    ∀ k ∈ characterNames, p'.count k "护" = p.count k "护" - (xs.map cardV).count (cardV k) := by
  have reach := Reach.extend before.prev before.actual.raw
  have checked := List.all_eq_true.mp cost_nodes _ h.node
  simp only [costNode,pt,bne_self_eq_false,Bool.false_or,Bool.and_eq_true] at checked
  obtain ⟨old,minus,plus,pool,o,a,m⟩ :=
    charges_read h (Invariant.reachable_layout init.1 reach).1 pt paid
  obtain ⟨add,remove⟩ := before.no_other_cost dec init a m
  obtain ⟨_,result,written⟩ := Delta.patch_at h run (containsWrite_mem checked.2)
  rw [Rule.Progress.unit_call (body:=Stock.balances) ⟨_,_,rfl,rfl,rfl⟩] at result
  obtain ⟨ks,support,same⟩ := balance_exact pool _ _
  cases Except.ok.inj (same.symm.trans result)
  intro k mem
  have off : k ∉ Deal.boardNames := (by decide : ∀ a ∈ Deal.characterNames, a ∉ Deal.boardNames) k mem
  rw [afterP.count _ _ _ written,pre.count _ _ _ o,Notice.Use.pool_read support,Ledger.Pool.visible]
  simp only [off,if_false,Ledger.Pool.proposed,net,Ledger.append,cost_sum]
  have yes : measure (k,"护") plus = 0 := add k
  have no : measure (k,"护") minus = 0 := remove k
  rw [yes,no,Nat.zero_add,Nat.add_zero]

end Joint.ModuleSupport.Origin.Track
