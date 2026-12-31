import Protagonist.ModulePlacedEligibility
import Protagonist.ModuleReadNames

/-! 各通知的正式步回接，次日限牌需与先前同轮的揭示同步。 -/
namespace Joint.ModuleSupport.Delta
open Rule Rule.Machine Rule.Space Rule.Space.Safety Rule.Space.Cost Rule.Casting Rule.Deal
  Rule.Deal.Evidence Rule.Progress Rule.Round SlotRelation CastStage
set_option maxRecDepth 27000
set_option maxHeartbeats 2100000

variable {z : Seed} {g : Input} {d : Digits} {cap i : Nat} {q : Query}
  {root s u t : State} {a : String} {n : Normal} {l : Label}
  {ms : List Message} {r : Read} {v : Joint.View} {c : Context}

def dueDay (m : String) (c : Context) (r : Read) :=
  m == "LL" && r.prior.cycle ≤ 2 && c.notifications.any fun t =>
    t.index < r.index && t.kind == "揭示" && t.msg.2[1]? == some "密钥" &&
    t.prior.cycle == r.prior.cycle && t.prior.day + 1 == r.prior.day

theorem placement_actual (dec : Decoded z g cap i d) (init : Start q (d.json z g) root)
    (prev : Reach program root s) (norm : normalize program s = .ok (some n))
    (lab : l ∈ n.labels) (ran : execute program s n l = .ok u)
    (seen : SeenPanel s u a r) (auth : a ∈ who)
    (phase : s.now.lookup "phase" = some (.key "文本" "2"))
    (due : dueDay z.m c r = true ↔ V.n (Invariant.nat s.now "day") ∈ Invariant.items s.now "keyDays") :
    Origins.PlacementOK c (exactScope z g d) r := by
  have next := Reach.extend prev (edge_iff.mpr ⟨n,norm,lab,ran⟩)
  obtain ⟨pc,dest,xs,ys,left,right,places,lib,hx,hy,choice,move,size,link,run⟩ :=
    placed_move init.1 prev norm lab ran phase
  have ok (v : V) (mem : v ∈ right) :=
    allowed_spot dec init prev pc auth link run (choice.valid mem)
  have typed (v : V) (mem : v ∈ right) : ∃ k, v = V.key "位置" k :=
    (ok v mem).imp (fun _ h => h.1)
  have same := exposed init.1 prev next pc dest hx hy choice move typed seen
  unfold Origins.PlacementOK
  split
  · exact trivial
  change (((panelRows r.msg.2).filterMap coverBack).length == if dueDay z.m c r then 1 else 3) =
    true ∧ ∀ k ∈ ((panelRows r.msg.2).filterMap coverBack).filter characterNames.contains,
      qualify z g d r.prior k
  constructor
  · have width := same.length_eq.trans size
    rw [List.length_map] at width
    simp only [beq_iff_eq,width,jWidth,due]
  · intro k mem
    obtain ⟨hidden,card⟩ := List.mem_filter.mp mem
    obtain ⟨x,e,h⟩ := ok _ (same.subset (List.mem_map_of_mem (f := V.key "位置") hidden))
    cases e
    rw [seen.before]
    exact h (List.contains_iff_mem.mp card)

def KeysAt (m : String) (root t : State) (a : String) (c : Context) : Prop :=
  ∀ ⦃s u : State⦄ ⦃n l ms⦄ ⦃r : Read⦄, Reach program root s → Reach program u t →
    normalize program s = .ok (some n) → l ∈ n.labels → execute program s n l = .ok u →
    EffectSupport.published s n l.values = .ok ms → r ∈ slice s a ms → s.pc = pcAt "后手放置" →
    a ∈ who → r ∈ c.notifications → r.kind = "盘面" → SeenPanel s u a r →
    (dueDay m c r = true ↔ V.n (Invariant.nat s.now "day") ∈ Invariant.items s.now "keyDays")

theorem placement_observed (dec : Decoded z g cap i d) (init : Start q (d.json z g) root)
    (reach : Reach program root t) (other : q.header.m ≠ "FS")
    (sync : KeysAt z.m root t v.seat (observed t q v)) (mem : r ∈ (observed t q v).notifications) :
    Origins.PlacementOK (observed t q v) (exactScope z g d) r := by
  by_cases both : r.prior.phase = "2" ∧ r.kind = "盘面"
  · have record := mem
    simp only [observed,beq_iff_eq,other,if_false,extract,List.mem_filter] at record
    obtain ⟨s,u,n,l,ms,prev,norm,lab,ran,sent,hit,post⟩ :=
      (active_reads (start_log init) reach _ _).mp record.1
    have auth : v.seat ∈ who := by
      apply Decidable.byContradiction;intro off
      exact no_panel (outside_seat init.1 reach off) record.1 both.2
    have safe := intact_origin dec init
    have seen := seen_panel init.1 prev norm lab ran sent auth safe hit both.2
    have phase := (received_time init.1 (start_log init) prev auth safe).2.2
    rw [← seen.before,both.1] at phase
    obtain ⟨env,x,out,e⟩ := transit_norm init.1 prev norm lab ran
    have pc := e.pc.trans (congrArg pcAt (phase_two init.1 prev phase e.pc))
    exact placement_actual dec init prev norm lab ran seen auth phase
      (sync prev post norm lab ran sent hit pc auth mem both.2 seen)
  · unfold Origins.PlacementOK
    split
    · exact trivial
    · rename_i h
      simp at h
      exact False.elim (both h)

end Joint.ModuleSupport.Delta
