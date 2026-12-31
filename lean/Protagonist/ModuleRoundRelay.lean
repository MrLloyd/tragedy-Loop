import Protagonist.ModuleRoundBulletin
import Protagonist.ModuleUseDenySide
import Protagonist.ModuleNoticeAnnounce

/-! 妹妹内调所发出的友好声明与写入 activeUse 的同一键，一次求值同时见证。 -/
namespace Joint.ModuleSupport.Delta.StartRound
open Rule Rule.Machine Rule.Space Rule.Space.Safety Rule.Space.Cost Rule.Casting Rule.Deal
  Rule.Deal.Evidence Rule.Progress Rule.Round Rule.Event.Evidence SlotRelation CastStage Origin
set_option maxRecDepth 25000
set_option maxHeartbeats 2900000

variable {j : Lean.Json} {root s t : State} {a : String} {n : Normal} {l : Label}
  {ms : List Message} {env : Row} {mid post : Snapshot} {raw wire : V}
  {old : List Message} {lib : Library} {snap : Snapshot}
variable {u x : State} {pre tail middle late : List Read} {e : Section} {r : Read}
    {z : Seed} {g : Input} {d : Digits} {cap i : Nat} {q : Query} {v : Joint.View}
open Rule.Friendly Rule.Ledger.Friend
variable {after : State} {key : Key} {arg : V} {m : Message}

theorem delegate (h : FromStep s n l ms env mid raw old post wire)
    (ran : execute program s n l = .ok after) (point : n.node.point = 205) :
    ∃ x, after.now.lookup "activeUse" = some (.just x) ∧
      eval program.library (Rule.Source.view mid) env relay = .ok x ∧
      eval program.library (Rule.Source.view mid) env (announcement actorSeat relay) = .ok raw := by
  have graph : program.nodes.all (fun n => n.point != 205 ||
      (Rule.Agree.containsWrite n.effect.patch "activeUse" (.un .just relay) &&
       sameE n.effect.messages (announcement actorSeat relay))) = true := by decide +kernel
  have shape := List.all_eq_true.mp graph _ h.node
  simp only [point,bne_self_eq_false,Bool.false_or,Bool.and_eq_true] at shape
  obtain ⟨_,ev,put⟩ := patch_at h ran (Rule.Agree.containsWrite_mem shape.1)
  rw [eval.eq_4] at ev
  obtain ⟨x,read,eq⟩ := ok_bind ev
  cases eq
  have sent := h.read
  rw [Rule.Source.actual_view h.node,sameE_eq shape.2] at sent
  exact ⟨_,put,read,sent⟩

theorem delegate_key (init : Start q (d.json z g) root)
    (read : Notice.ReadAt root t v.seat r s after n l ms env mid raw old post wire m)
    (point : n.node.point = 205) :
    ∃ key arg, after.now.lookup "activeUse" = some (.just ((Ledger.Friend.holder key).pair arg)) ∧
      eval program.library (Rule.Source.view mid) env relay = .ok ((Ledger.Friend.holder key).pair arg) ∧
      eval program.library (Rule.Source.view mid) env (announcement actorSeat relay) = .ok raw := by
  obtain ⟨u,put,ev,done⟩ := delegate read.origin read.execute point
  have fresh := Reach.extend read.prev (edge_iff.mpr ⟨_,read.norm,read.lab,read.execute⟩)
  obtain ⟨_,value,ty⟩ := (Invariant.reachable_layout init.1 fresh).1.1 "activeUse" _ rfl
  cases Option.some.inj (put.symm.trans value)
  rcases typed_opt ty with empty|⟨_,eq,held⟩
  · contradiction
  cases eq
  obtain ⟨_,arg,rfl,key,_⟩ := typed_pair held
  obtain ⟨_,_,rfl,actor,num⟩ := typed_pair key
  obtain ⟨a,rfl⟩ := typed_key actor
  obtain ⟨id,rfl⟩ := typed_nat num
  exact ⟨(a,id),arg,put,ev,done⟩


theorem relay_forward (h : FromStep s n l ms env mid raw old post wire)
    (ran : execute program s n l = .ok after) (point : n.node.point = 205)
    (active : after.now.lookup "activeUse" = some (.just ((Ledger.Friend.holder key).pair arg))) :
    ∃ args, Message.mk who "友好声明" (key.1 :: toString key.2 :: args) ∈ old := by
  obtain ⟨x,put,ev,done⟩ := delegate h ran point
  cases V.just.inj (Option.some.inj (active.symm.trans put))
  exact (Notice.Use.announcement_args done (sequence h.decoded) ev).1

theorem relay_back (init : Start q (d.json z g) root)
    (read : Notice.ReadAt root t v.seat r s after n l ms env mid raw old post wire m)
    (kind : r.kind = "友好声明") (point : n.node.point = 205) :
    ∃ key tail args, after.now.lookup "activeUse" = some (.just ((Ledger.Friend.holder key).pair tail)) ∧
      m.args = key.1 :: toString key.2 :: args := by
  obtain ⟨key,arg,put,ev,done⟩ := delegate_key init read point
  obtain ⟨args,eq⟩ := (Notice.Use.announcement_args done
    (sequence read.origin.decoded) ev).2 m read.inside (read.name.trans kind)
  exact ⟨key,arg,args,put,eq⟩

end Joint.ModuleSupport.Delta.StartRound
