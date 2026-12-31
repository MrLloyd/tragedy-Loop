import Protagonist.ModuleRoundAccrue
import Protagonist.ModuleRoundAI
import Protagonist.ModuleHeaderCount

/-! 复原点的双向授予守卫。前轮发生的遗言必兑现于下一轮，
    其他成立的待授标记必有当轮事件或 AI 的同史声明。 -/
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

theorem monotone (init : Flow.beginGame program extra j = .ok root)
    (prev : Reach program root s) (rest : Reach program s t) : loopN s ≤ loopN t := by
  induction rest with
  | initial => exact Nat.le_refl _
  | @extend u t l before edge ih =>
    have reach := follow prev before
    obtain ⟨_,_,_,_,h⟩ := transit Invariant.installed_verify init reach edge
    exact Nat.le_trans ih (h.loop_advance (Invariant.reachable_layout init reach).1).1

theorem strictly_earlier (dec : Decoded z g cap i d) (init : Start q (d.json z g) root)
    (prev : Reach program root s) (rest : Reach program s t)
    (kind : e.start.kind = "事件") (earlier : e.start.prior.cycle < loopN s)
    (member : e.start ∈ records {} 0 (visible t a)) :
    e.start ∈ records {} 0 (visible s a) := by
  induction rest with
  | initial => exact member
  | @extend u t l before edge ih =>
    have path := follow prev before
    obtain ⟨n,ms,act⟩ := advance_step edge
    rw [act.rows] at member
    apply ih
    apply (List.mem_append.mp member).resolve_right
    intro fresh
    obtain ⟨pre,tail,eq⟩ := List.append_of_mem fresh
    have hop : Hop a u t (pre ++ e.start :: tail) :=
      ⟨n,l,ms,act.norm,act.lab,act.ran,act.sent,eq.symm⟩
    obtain ⟨_,_,_,_,_,_,_,_,_,h,_⟩ := hop_301 init dec path hop kind
    have time := (received_time init.1 (Finale.initial_control init.1).1 path h.seat
      (intact_origin dec init)).1
    have old : e.start.prior.cycle = loopN u := by rw [h.prior,loopN,Invariant.nat,time]
    exact (Nat.not_lt_of_le (monotone init.1 prev before)) (old ▸ earlier)

variable {vs : Joint.Target} {ls : List Label} {b : Bool}

theorem fulfills (cols : q.target = v :: vs) (dec : Decoded z g cap i d)
    (init : Start q (d.json z g) root) (run : replay program root ls = .ok t)
    (hit : exactView q.target t = true)
    (data : PhaseSection root t v.seat e s u x pre tail middle late)
    (ok : test e.start = true) (pending : s.now.lookup "dueGrant" = some (.b b))
    (due : expectedDue (observed t q v) z e = true)
    (seen : storySeen (observed t q v) z g d e = true) : b = true := by
  have mode := (Bool.and_eq_true_iff.mp due).1
  simp only [Bool.or_eq_true,beq_iff_eq] at mode
  obtain ⟨event,mem,story⟩ := List.any_eq_true.mp seen
  simp only [Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff,beq_iff_eq,List.contains_iff_mem] at story
  obtain ⟨⟨⟨time,name⟩,yes⟩,clean⟩ := story
  obtain ⟨_,_,_,line⟩ := observed_dates cols init run hit dec _ mem
  obtain ⟨_,_,_,act,_,pc,_,_,cycle,same,_⟩ := source init.1 data.pre (intact_origin dec init) data.entry ok
  have after : Reach program x t := by
    rcases data.ending with ⟨_,_,eq⟩|⟨_,_,_,_,hop,rest,_⟩
    · rw [eq];exact .initial
    · obtain ⟨_,edge⟩ := hop.real
      exact follow (.extend .initial edge) rest
  have past := follow (.extend .initial act.edge) (follow data.walk.reach after)
  rw [same,cycle] at time
  have record : event.start ∈ records {} 0 (visible t v.seat) ∧ event.start.kind = "事件" := by
    have off : event ∈ sections (·.kind == "事件") (records {} 0 (visible t v.seat)) := by
      unfold observed at mem
      split at mem
      · contradiction
      · exact mem
    obtain ⟨pre,r,tail,all,tag,eq⟩ := (sections_iff _ _ _).mp off
    rw [eq,all]
    exact ⟨by simp,beq_iff_eq.mp tag⟩
  have earlier := strictly_earlier dec init data.pre past record.2 (by omega) record.1
  have actual := (gets_paid dec init record.2 mode name yes
    (fun h => clean (List.contains_iff_mem.mpr h)) line data.pre pc (by decide) earlier).2
  have paid : Effect s "复原" := actual (by rw [register,if_pos (by decide : "复原" ∈ startKeys),time])
  simpa [Effect,pending] using paid

theorem grant_complete (cols : q.target = v :: vs) (dec : Decoded z g cap i d)
    (init : Start q (d.json z g) root) (run : replay program root ls = .ok t)
    (hit : exactView q.target t = true) (other : q.header.m ≠ "FS")
    (mem : e ∈ (observed t q v).starts) :
    Origins.GrantOK (observed t q v) (exactScope z g d) e := by
  obtain ⟨_,_,_,_,_,_,_,data,_⟩ := current dec init (replay_reach run) other mem
  have ok := valid other mem
  refine grant_of_due dec init data ok (Calendar.count cols init dec) ?_
  intro bit read
  refine ⟨?_,fulfills cols dec init run hit data ok read⟩
  intro flag
  subst bit
  exact step_reason init.1 (intact_origin dec init) data ok (originates dec init other data.seat) read

end Joint.ModuleSupport.Delta.StartRound
