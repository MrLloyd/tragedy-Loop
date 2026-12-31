import Protagonist.ModuleEndRawSlot
import Protagonist.SlotFields

/-! 第 80 点查询 F2.槽的五个字段来自同一个真实分配。逐字段证明
    初始制作表与此时授权视图一致，再沿正式调用的同一库求值。 -/
namespace Joint.ModuleSupport.Delta
open Rule Rule.Machine Rule.Space.Cost Rule.Space.Safety Rule.Progress Rule.Deal.Evidence
  Rule.Deal Rule.Casting SlotRelation CastStage Real Origin Origins
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

variable {a : String} {root u : State} {e : Section}
  {q : Query} {r : Seed} {g : Input} {d : Digits} {cap i : Nat}
  {env : Row} {raw : V} {old : List Message}


open StartRound
variable {s t x y : State} {k : String} {vis : Joint.View} {b : Read}
    {pre tail xs : List Read} {n : Normal} {l : Label} {ms : List Message}


namespace ConditionCard
open Rule.Space
variable {x y w : Slot} {stock : List Slot} {code : Nat}

theorem five {p : Structure} (load : Make.loadSlots r.m p = .ok g.p) :
    Make.fieldRow r.m p = Make.fieldRow r.m g.p := by
  unfold Make.loadSlots at load
  obtain ⟨_,_,more⟩ := ok_bind load
  split at more <;> try contradiction
  obtain ⟨_,_,more⟩ := ok_bind more
  split at more <;> try contradiction
  obtain ⟨_,_,done⟩ := ok_bind more
  have eq := congrArg (Make.fieldRow r.m) (Except.ok.inj done)
  exact eq

theorem extended (dec : Decoded r g cap i d) (init : Start q (d.json r g) root)
    (reach : Reach Round.program root u) :
    PartialRead.Extends (SlotValid.view (Make.fieldRow r.m g.p)) (view 80 u) := by
  intro w k x hit
  cases w with
  | frozen => contradiction
  | past =>
    have blank : (SlotValid.view (Make.fieldRow r.m g.p)).pastTy = [] := rfl
    rw [readAt,blank,List.lookup_nil] at hit
    contradiction
  | now =>
    have field : (visibleRow Casting.schema 0 .now (Make.fieldRow r.m g.p)).lookup k = some x := need_hit hit
    have mem := (read_scope (RawSupport.lookup_mem field)).2
    change need _ ((view 80 u).now.lookup k) = .ok x
    have access : ∀ k ∈ SlotFields.keys, (view 80 u).now.lookup k = u.now.lookup k := by
      intro key m
      simp only [SlotFields.keys,List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl|rfl|rfl|rfl <;> exact window (by rfl)
    have locked (k) (m : k ∈ SlotFields.keys) :
        (view 80 u).now.lookup k = (CastWire.expected r g d).lookup k :=
      (access k m).trans (configured dec init reach (by
        simp only [SlotFields.keys,List.mem_cons,List.not_mem_nil,or_false] at m
        rcases m with rfl|rfl|rfl|rfl|rfl <;> decide))
    simp only [Make.fieldRow,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
    rcases mem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      rw [locked _ (by decide)] <;> rfl

theorem stock_at (dec : Decoded r g cap i d) (init : Start q (d.json r g) root)
    (reach : Reach Round.program root u) (loaded : ∃ p, Make.loadSlots r.m p = .ok g.p) (ctx : Row) :
    eval judgements (view 80 u) ctx slots = .ok (.many .seq slotT (g.p.slots.map encoded)) := by
  obtain ⟨p,load⟩ := loaded
  have data := actual_stock load
  rw [five load] at data
  have link : locate "F2.槽" judgements =
      some (pureDef "F2.槽" (seqT slotT) slotExpr,SlotValid.deps.drop 4) := rfl
  change eval _ _ _ (expr "F2.槽") = _
  rw [SlotValid.call link]
  exact PartialRead.success (extended dec init reach) data

end ConditionCard

end Joint.ModuleSupport.Delta
