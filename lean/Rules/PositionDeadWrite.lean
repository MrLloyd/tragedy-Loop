import Rules.PositionDeadResolve
import Rules.EventSourceWrite

/-! 普通复活只删旧尸。G3 提交从旧尸中过滤复活者，再与冻结死亡边取并集。
    新集合显式去重，故即使一个来源重复请求也不会复制尸体。 -/
namespace Rule.Position.Dead
open Casting Deal Deal.Evidence Space.Safety Space.Cost Death Event.Evidence Invariant
set_option maxRecDepth 24000
set_option maxHeartbeats 1800000

def OnBoard (positions dead : List V) := dead ⊆ positions ∧ dead.Nodup

def Holds (r : Row) := OnBoard (located r) (items r "dead")

theorem OnBoard.more {xs ys dead} (h : OnBoard xs dead) (inc : xs ⊆ ys) :
    OnBoard ys dead := ⟨fun _ mem => inc (h.1 mem), h.2⟩

theorem Holds.visible {s : Snapshot} (h : Holds s.now) : Holds (Source.view s).now := by
  simpa only [Holds,located,items,Source.view,restrict,
    visible_lookup Ledger.shared_fields.2.1,visible_lookup Ledger.shared_fields.2.2] using h

def revive := keep "原死" (f "dead") cardT (no ((f "revived").has (v "原死")))

theorem after_keep {lib s env name test out}
    (old : Holds s.now)
    (run : eval lib s env (keep name (f "dead") cardT test) = .ok out) :
    ∃ ys, out = .many .seq cardT ys ∧ OnBoard (located s.now) ys := by
  obtain ⟨_,xs,ys,read,rfl,sub⟩ := Ledger.keep_sublist run
  rw [f,eval.eq_3,readAt] at read
  rw [Holds,items,need_hit read] at old
  exact ⟨_,rfl,fun _ h => old.1 (sub.subset h),old.2.sublist sub⟩

theorem unique_nodup {lib s env x out}
    (run : eval lib s env (unique x) = .ok out) :
    ∃ t ys, out = .many .seq t ys ∧ ys.Nodup := by
  rw [unique,eval.eq_4] at run
  obtain ⟨_,cast,seq⟩ := ok_bind run
  rw [eval.eq_4] at cast
  obtain ⟨a,_,set⟩ := ok_bind cast
  cases a <;> try contradiction
  cases set
  cases seq
  exact ⟨_,_,rfl,Space.nodup_uniq _⟩

theorem after_union {lib s env out}
    (old : Holds s.now)
    (froze : ∃ x, s.now.lookup "frozenDeath" = some x ∧ Protected (located s.now) x)
    (run : eval lib s env deadAfter = .ok out) :
    ∃ t ys, out = .many .seq t ys ∧ OnBoard (located s.now) ys := by
  obtain ⟨t,ys,rfl,fresh⟩ := unique_nodup run
  refine ⟨_,_,rfl,?_,fresh⟩
  intro card h
  obtain ⟨_,r,h⟩ := Source.cast_mem run (show Has card _ from ⟨_,_,_,rfl,h⟩)
  obtain ⟨_,r,h⟩ := Source.cast_mem r h
  rcases Agree.from_cat r h with ⟨_,e,hit⟩|⟨_,e,hit⟩
  · obtain ⟨ys,rfl,h⟩ := after_keep old e
    obtain ⟨_,_,_,eq,mem⟩ := hit
    cases eq
    exact h.1 mem
  · obtain ⟨_,e,hit⟩ := Source.cast_mem e hit
    obtain ⟨_,read,a,b,rfl,cover⟩ := froze
    rw [frozen,E.first,f,eval.eq_4,eval.eq_3,readAt,read] at e
    cases e
    exact cover card hit

def clearEntry := pureDef "G5.清死" (seqT cardT) (.empty .seq cardT)
def freezeEntry := pureDef "G3.冻结死亡" changesTy (.call "G3.冻结请求" (f "deathRequests"))
def deadEntry := pureDef "G3.死亡集" (seqT cardT) deadAfter

theorem clear_link : locate clearEntry.key Round.program.library =
    some (clearEntry,suffix Round.program.library clearEntry.key) := rfl
theorem freeze_link : locate freezeEntry.key Round.program.library =
    some (freezeEntry,suffix Round.program.library freezeEntry.key) := rfl
theorem dead_link : locate deadEntry.key Round.program.library =
    some (deadEntry,suffix Round.program.library deadEntry.key) := rfl

def requestSuffix (lib : Library) := suffix lib freezeRequest.key
theorem request_link : Linked Round.program.library := by
  let lib := Round.program.library
  exact ⟨requestSuffix lib,suffix (requestSuffix lib) resolve.key,rfl,rfl⟩
theorem request_link' : Linked (suffix Round.program.library freezeEntry.key) := by
  let lib := suffix Round.program.library freezeEntry.key
  exact ⟨requestSuffix lib,suffix (requestSuffix lib) resolve.key,rfl,rfl⟩

theorem cleared {s env out}
    (run : eval Round.program.library s env (expr "G5.清死") = .ok out) :
    out = .many .seq cardT [] := by
  obtain ⟨_,_,body⟩ := Event.Bound.call_result clear_link run
  change eval _ _ _ (.empty .seq cardT) = _ at body
  rw [E.empty,eval.eq_1] at body
  cases body
  rfl

theorem pre_freeze {s env out}
    (run : eval Round.program.library s env (expr "G3.冻结死亡") = .ok out) :
    Protected (located s.now) out := by
  obtain ⟨_,_,body⟩ := Event.Bound.call_result freeze_link run
  exact from_request request_link' body

theorem committed {s env out}
    (old : Holds s.now)
    (froze : ∃ x, s.now.lookup "frozenDeath" = some x ∧ Protected (located s.now) x)
    (run : eval Round.program.library s env (expr "G3.死亡集") = .ok out) :
    ∃ t ys, out = .many .seq t ys ∧ OnBoard (located s.now) ys := by
  obtain ⟨_,_,body⟩ := Event.Bound.call_result dead_link run
  exact after_union old froze body

end Rule.Position.Dead
