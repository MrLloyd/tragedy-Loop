import Protagonist.ModuleRoundWalk
import Protagonist.ModuleRoundPast
import Protagonist.ModuleEndPeople
import Protagonist.ModuleOriginsStart

/-! 用同一复原步的三层快照还原 G6 的全部读值。
    待授牌从步前读取，角色与实物用复原预写后的盘，旧值来自上轮快照。 -/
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
open Rule.Death Real
variable {b : Panel} {w : Row}

def preKeys := history ++ ["dueGrant","m","loops","loop"]

structure GrantView (z : Seed) (g : Input) (d : Digits) (e : Section)
    (snap : Snapshot) (due : Bool) : Prop where
  old : Prev e.start.prior e.start.post.cycle snap
  current : ∃ r, Board z g d r e.start.post snap
  names : ListedPanel g e.start.post
  valid : ∀ x, host x ∈ g.names → x ∈ characterNames
  mode : snap.now.lookup "m" = some (.key "模组" z.m)
  total : snap.now.lookup "loops" = some (.n z.loops)
  round : snap.now.lookup "loop" = some (.n e.start.post.cycle)
  pending : snap.now.lookup "dueGrant" = some (.b due)
  live : ∀ lib, Ledger.LiveLink lib → ∀ env, ∃ ys : List String,
    eval lib snap env Deal.live = .ok (.many .seq cardT (ys.map (V.key "卡"))) ∧
      ys.Perm e.start.post.living

theorem available : (preKeys ++ boardKeys).all
    (fun k => (grant program.schema 310 .now k).isSome) = true := by decide +kernel

theorem inputs : program.nodes.all fun n => n.key != "复原" ||
    (preKeys.all (Rule.Source.prior n) &&
     boardKeys.all (fun k => !(n.effect.patch.map Prod.fst).contains k)) := by decide +kernel

theorem views (h : FromStep s n l ms env mid raw old post wire) (key : n.node.key = "复原")
    (ran : execute program s n l = .ok u) :
    (∀ k ∈ preKeys, (Rule.Source.view mid).now.lookup k = s.now.lookup k) ∧
    (∀ k ∈ boardKeys, (Rule.Source.view mid).now.lookup k = u.now.lookup k) := by
  have read (k) (m : k ∈ preKeys ++ boardKeys) :
      (Rule.Source.view mid).now.lookup k = mid.now.lookup k := by
    obtain ⟨_,vis⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp available k m)
    exact visible_lookup vis _
  have gates := List.all_eq_true.mp inputs _ h.node
  simp only [key,bne_self_eq_false,Bool.false_or,Bool.and_eq_true,List.all_eq_true] at gates
  constructor
  · exact fun k m => (read k (List.mem_append_left _ m)).trans (h.frame (gates.1 k m))
  intro k m
  obtain ⟨_,ws,done⟩ := h.after
  have stop : k ∉ _ := (show k ∉ n.node.effect.patch.map Prod.fst by simpa using gates.2 k m)
  have eq : u.now = post.now := congrArg State.now (h.recorded ran)
  rw [read _ (List.mem_append_right _ m),eq]
  exact ((install_frame done).2.2 _ (.inl (by rw [writes_names ws];exact stop))).symm

theorem gift_view (dec : Decoded z g cap i d) (init : Start q (d.json z g) root)
    (data : PhaseSection root t a e s u x pre tail middle late)
    (ok : test e.start = true) (act : ActualStep s u n l ms) (key : n.node.key = "复原")
    (h : FromStep s n l ms env mid raw old post wire) :
    ∃ due, s.now.lookup "dueGrant" = some (.b due) ∧
      GrantView z g d e (Rule.Source.view mid) due := by
  obtain ⟨before,after⟩ := views h key act.ran
  have safe := intact_origin dec init
  obtain ⟨_,_,_,_,_,pc,_,_,cycle,same,seen⟩ := source init.1 data.pre safe data.entry ok
  obtain ⟨_,_,_,leg⟩ := act.transit init.1 data.pre
  have dest := onward leg pc
  have board := board_at dec init data.after dest (by decide) (by decide) data.seat after
  obtain ⟨_,read,ty⟩ := (Invariant.reachable_layout init.1 data.pre).1.1 "dueGrant" _ rfl
  obtain ⟨due,rfl⟩ := typed_bit ty
  refine ⟨due,read,?_,?_,?_,fun _ => listed dec init,?_,?_,?_,(before _ (by decide)).trans read,?_⟩
  · rw [same,cycle,seen.before]
    exact previous init.1 safe data.pre pc data.seat (fun k m => before k (List.mem_append_left _ m))
  · rw [seen.after]
    exact ⟨_,board⟩
  · rw [seen.after]
    exact board.sites.listed dec init data.after
  · exact (before _ (by decide)).trans (configured dec init data.pre (k := "m") (by decide))
  · exact (before _ (by decide)).trans (configured dec init data.pre (k := "loops") (by decide))
  · rw [same,seen.before,before _ (by decide)]
    exact (received_time init.1 (Finale.initial_control init.1).1 data.pre data.seat safe).1
  · intro lib link
    rw [seen.after]
    exact board.people init data.after link


end Joint.ModuleSupport.Delta.StartRound
