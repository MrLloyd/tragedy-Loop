import Protagonist.ModuleEventBalance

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

/-! G3 的角色格不走版图密的封顶分支。取旧盘实物、预写扣除、增加
    以及同一次收支的后盘收件，得到每一格的精确等式。 -/
open Rule.Ledger Delta
variable {pool : Ledger.Pool} {p p' : Panel}

theorem character_net (h : FromStep t n l ms env mid raw old post wire)
    (run : execute Round.program t n l = .ok u)
    (slot : ("tokens",Casting.expr "G3.收支") ∈ n.node.effect.patch)
    (input : Ledger.Reads (Source.view mid) pool) (afterP : Supplies u.now p')
    (notBoard : k ∉ Deal.boardNames) (kind : String) :
    p'.count k kind = Ledger.net (k,kind) pool.old pool.minus pool.plus := by
  obtain ⟨_,result,written⟩ := Delta.patch_at h run slot
  rw [Rule.Progress.unit_call (body:=Stock.balances) ⟨_,_,rfl,rfl,rfl⟩] at result
  obtain ⟨ks,support,same⟩ := balance_exact input _ _
  cases Except.ok.inj (same.symm.trans result)
  rw [afterP.count _ _ _ written,Notice.Use.pool_read support,Ledger.Pool.visible]
  simp only [notBoard,if_false,Ledger.Pool.proposed]

theorem stock_flow (h : FromStep t n l ms env mid raw old post wire)
    (run : execute Round.program t n l = .ok u)
    (slot : ("tokens",Casting.expr "G3.收支") ∈ n.node.effect.patch)
    (unchanged : prior n.node "tokens" = true)
    (input : Ledger.Reads (Source.view mid) pool)
    (pre : Supplies t.now p) (afterP : Supplies u.now p')
    (k kind : String) (nonboard : k ∉ Deal.boardNames) :
    p'.count k kind = p.count k kind - measure (k,kind) pool.minus + measure (k,kind) pool.plus := by
  have val := input.old
  rw [Source.view,restrict,visible_lookup tokenAccess.1,h.frame unchanged] at val
  rw [pre.count _ _ _ val]
  exact character_net h run slot input afterP nonboard kind

end Joint.ModuleSupport.Origin.Track
