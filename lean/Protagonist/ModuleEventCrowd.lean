import Protagonist.ModuleEventActor

/-! 群体事件只使用原区实尸数与该区实密，不按虚位计数。
    发生门槛独立于发生后的全版图效果判定。 -/
namespace Joint.ModuleSupport.Origin
open Rule Rule.Agree Rule.Space.Cost Rule.Space.Safety Rule.Machine
  Rule.Deal Rule.Deal.Evidence Rule.Event.Evidence SlotRelation CastStage Real Delta
open Rule.Casting hiding card
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {q : Query} {r : Seed} {g : Input} {d : Digits} {cap i : Nat}
    {root s u t : State} {n : Normal} {l : Label} {ms : List Message}
    {env : Row} {mid post : Snapshot} {raw wire : V} {old : List Message}
    {a : String} {e : Section} {note key actor : String}

variable {snap : Snapshot} {item : Item} {p : Panel} {w : Row}

theorem EventAt.zone_density (h : EventAt snap item) (b : Board r g d w p snap)
    (inside : item.actor ∈ boardNames) (lib : Library) (env : Row) :
    eval lib snap env (Stock.amount (fromArea Rule.Event.byZone) "密") =
      .ok (.n (p.count item.actor "密")) := by
  obtain ⟨xs,lk,_⟩ := b.stock
  rw [b.sync.count item.actor "密" _ lk]
  refine Ledger.total_exact (field_now (b.funds.trans lk)) ?_
  intro z m
  let ctx := ("扣加项",Ledger.row z)::("数",V.n m)::env
  have key : eval lib snap ctx (token "密") = .ok (.key "种类" "密") := by rw [token,E.key,eval.eq_1];rfl
  exact Death.eval_at_bin .pair (Ledger.area_value (by decide +kernel) (h.zone inside lib ctx) inside) key

theorem EventAt.corpses (h : EventAt snap item) (b : Board r g d w p snap)
    (inside : item.actor ∈ boardNames) (pos : Invariant.Position w) (lib : Library) (env : Row) :
    eval lib snap env (Rule.Event.corpses Rule.Event.byZone) =
      .ok (.n (p.dead.countP (p.zone · == item.actor) + p.count item.actor "密")) := by
  obtain ⟨_,read,typed⟩ := b.full "dead" _ rfl
  obtain ⟨_,rfl,all⟩ := typed_many typed
  obtain ⟨ys,rfl⟩ := key_rows all
  have same (a : String) : a ∈ ys ↔ a ∈ p.dead := by
    rw [b.sites.dead,Invariant.items,read];simp
  have unique := pos.noCopy
  rw [Invariant.items,read] at unique
  have perm := permuted (no_dupes (V.key "卡") unique) b.sites.dead_unique same
  let localDead := keep "实尸" (f "dead") cardT ((atArea (v "实尸")).eq Rule.Event.byZone)
  let inZone := fun a => p.zone a == item.actor
  have kept : eval lib snap env localDead = .ok (.many .seq cardT ((ys.filter inZone).map (V.key "卡"))) := by
    refine keep_eval (by decide) (field_now (b.dead.trans read)) ?_ (by intros;rfl)
    intro a _ vs
    let ctx := ("实尸",V.key "卡" a)::("累计." ++ "实尸",V.many .seq cardT vs)::env
    have arg : eval lib snap ctx (v "实尸") = .ok (.key "卡" a) := by rw [v,eval.eq_2];rfl
    have here := b.region (k:="实区") (by decide) (by decide) arg
    change eval lib snap ctx _ = _
    rw [E.eq,atArea,Death.eval_at_bin _ here (h.zone inside lib ctx)]
    simp only [Binary.apply,Except.ok.injEq,V.b.injEq,Death.key_test,inZone]
  have count : eval lib snap env localDead.size = .ok (.n (p.dead.countP inZone)) := by
    rw [E.size,Death.eval_at_un _ kept,← perm.countP_eq,List.countP_eq_length_filter,
      ← List.length_map (f:=V.key "卡") (as:=ys.filter inZone)]
    rfl
  exact Death.eval_at_bin .add count (h.zone_density b inside lib env)

theorem EventAt.equal (h : EventAt snap item) (lib : Library) (env : Row) (k : String) :
    eval lib snap env (Rule.Event.actual.eq (event k)) = .ok (.b (item.key == k)) := by
  have read : eval lib snap env (event k) = .ok (.key "事件" k) := by rw [event,E.key,eval.eq_1];rfl
  rw [E.eq,Death.eval_at_bin _ (h.actual _ _) read]
  simp only [Binary.apply,Death.key_test]

def minimumAt (item : Item) := if item.key == "HSA.E7" then 0 else if item.key == "HSA.E9" then 1 else 2

theorem EventAt.minimum (h : EventAt snap item) (lib : Library) (env : Row) :
    eval lib snap env Rule.Event.minimum = .ok (.n (minimumAt item)) := by
  rw [Rule.Event.minimum,Death.eval_cond (h.equal lib env "HSA.E7"),
    Death.eval_cond (h.equal lib env "HSA.E9"),minimumAt]
  split
  · rw [E.n,eval.eq_1];rfl
  · split <;> rw [E.n,eval.eq_1] <;> rfl

theorem EventAt.meeting (h : EventAt snap item) (b : Board r g d w p snap)
    (inside : item.actor ∈ boardNames) (pos : Invariant.Position w)
    (group : item.crowd = true) (lib : Library) (env : Row) :
    eval lib snap env Rule.Event.meeting = .ok (.b (p.crowd item)) := by
  have crowd := h.collective lib env
  rw [group] at crowd
  exact and_eval crowd (Death.eval_at_bin .le (h.minimum _ _) (h.corpses b inside pos _ _))

end Joint.ModuleSupport.Origin
