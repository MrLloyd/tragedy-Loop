import Protagonist.ModuleIncidentArea

/-! 固定段无移动。310 无临时位置，311 也按无移动提交；312 和 313 必须有真实角色死亡，不能进入。 -/
namespace Joint.ModuleSupport.Origin.Incident
open Rule Rule.Machine Rule.Space Rule.Space.Cost Rule.Space.Safety Rule.Progress Rule.Round
  Rule.Casting Rule.Deal Rule.Deal.Evidence Rule.Event.Evidence Delta CastStage SlotRelation
set_option maxRecDepth 24000
set_option maxHeartbeats 2700000
variable {j : Lean.Json} {root s t u x : State} {a : String} {n : Normal} {l : Label}
  {ms : List Message} {env : Row} {mid post : Snapshot} {raw wire : V}
  {old : List Message} {lib : Library} {snap : Snapshot} {pre tail middle late : List Read}
  {e : Section} {r : Read} {z : Seed} {g : Input} {d : Digits} {cap i : Nat}
  {q : Query} {v : Joint.View} {note key actor : String}

open Rule.Source Rule.Event Rule.Agree
variable {b : V} {gate : E} {dest : Exit} {vs : List V}

theorem not_triggered (dec : Decoded z g cap i d) (init : Start q (d.json z g) root)
    (k : Keyed d e key) (f : Frame d root a e s n)
    (act : ActualStep s u n l ms) (pt : n.node.point = 312 ∨ n.node.point = 313) : False := by
  obtain ⟨_,_,_,_,_,_,hop,point,prior,started,_⟩ := f.before312 init dec act pt
  obtain ⟨_,_,_,_,_,_,before,frame⟩ := Frame.before311 (.inr prior) init dec hop point
  obtain ⟨_,look,cannot⟩ := (simple_state before init dec frame k).noTargets
  exact started.real look cannot

def stillKeys (n : Node) := !points.contains n.point ||
  ((n.point == 311 || (stableField n "loc" && stableField n "attached" &&
     (n.point == 310 || stableField n "settledLoc"))) &&
    (n.point != 310 || Track.selections.contains n.key) &&
    (n.point == 301 || n.point == 311 || n.point == 312 || stableField n "meter"))

theorem still_graph : program.nodes.all stillKeys = true := by decide +kernel

theorem same_sites (dec : Decoded z g cap i d) (init : Start q (d.json z g) root)
    (seat : a ∈ who) (k : Keyed d e key) (f : Frame d root a e s n)
    (reach : Reach program root s) (act : ActualStep s u n l ms) :
    Plot.shown u.now = Plot.shown s.now := by
  by_cases commit : n.node.point = 311
  · obtain ⟨_,_,_,_,_,_,before,frame⟩ := f.before311 init dec act commit
    have moves := (simple_state before init dec frame k).moves
    obtain ⟨loc,none⟩ := Track.no_shift dec init seat before act commit moves
    simp only [Plot.shown,Invariant.items,none,loc,before.no_partial moves,
      before.unchanged "loc" (by decide)]
  obtain ⟨_,_,_,tr⟩ := act.transit init.1 reach
  have good := List.all_eq_true.mp still_graph _ tr.mem
  have point := f.point init.1 (intact_origin dec init) act
  simp only [stillKeys,List.contains_iff_mem.mpr point,Bool.not_true,Bool.false_or,
    Bool.and_eq_true,beq_eq_false_iff_ne.mpr commit] at good
  by_cases choose : n.node.point = 310
  · have yes := good.1.2
    rw [choose,bne_self_eq_false,Bool.false_or] at yes
    have before : Track.Before root s u n l _ _ _ := ⟨reach,tr,List.contains_iff_mem.mp yes⟩
    have frame := f.resolve_left (by rw [choose];decide)
    have moves := (simple_state before init dec frame k).moves
    have prior := (before.board dec init seat).shown
    rw [prior,Plot.shown]
    simp only [Invariant.items,before.no_partial moves,before.unchanged "loc" (by decide)]
    rfl
  have same := good.1.1.2
  rw [beq_eq_false_iff_ne.mpr choose,Bool.false_or] at same
  rw [Plot.shown,Plot.shown,Invariant.items,Invariant.items,Invariant.items,Invariant.items,
    tr.unchanged same,tr.unchanged good.1.1.1.1]

theorem stable_place {xs : List (String × String)} {z : String}
    (nd : (xs.map Prod.fst).Nodup) (mem : (a,z) ∈ xs) : xs.lookup a = some z := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨fresh,next⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp mem with rfl|other
    · simp
    have diff : a ≠ x.1 := by
      intro eq
      apply fresh
      rw [← eq]
      exact List.mem_map_of_mem other
    cases x; rw [List.lookup_cons,beq_eq_false_iff_ne.mpr diff];exact ih next other

theorem distinct_all (p : Panel) (xs : List Msg) (ok : Distinct p) :
    Distinct (xs.foldl Panel.step p) := by
  induction xs generalizing p with
  | nil => exact ok
  | cons x xs ih =>
    apply ih
    unfold Panel.step
    split
    · exact ok.apply _
    exact ok

theorem same_place (dec : Decoded z g cap i d) (init : Start q (d.json z g) root)
    (reach : Reach program root t) (mem : e ∈ (observed t q v).events)
    (k : Keyed d e key) (inside : r ∈ e.body) :
    ∀ a z, (a,z) ∈ r.post.places → r.prior.zone a = z := by
  obtain ⟨_,_,_,_,_,_,_,_,_,seat,_⟩ := rewind init dec reach mem inside
  intro a z pos
  by_cases reported : r.kind = "盘面"
  · obtain ⟨_,_,_,_,_,prev,act,prior,afterP,_,f⟩ := from_body init dec reach mem inside reported
    have first := Sites.reachable init.1 prev seat (intact_origin dec init)
    have last := Sites.reachable init.1 (.extend prev act.edge) seat (intact_origin dec init)
    rw [afterP] at pos
    have found := (last.places _ _).mp (stable_place last.placeKeys pos)
    rw [Plot.ShownAt,same_sites dec init seat k f prev act] at found
    rw [prior,Panel.zone,(first.places _ _).mpr found];rfl
  have intact := (Track.read_shape init dec reach mem inside).2 reported
  obtain ⟨_,_,_,_,_,prev,act,hit,_,_,_⟩ := rewind init dec reach mem inside
  have prior := (Sites.reachable init.1 prev seat (intact_origin dec init))
  have good := (records_iff _ _ _ _).mp hit
  obtain ⟨before,_,_,_,eq⟩ := good
  rw [intact] at pos
  have uniq : (r.prior.places.map Prod.fst).Nodup := by
    rw [eq]
    exact (distinct_all _ _ ⟨prior.placeKeys,prior.dead_unique⟩).1
  rw [Panel.zone,stable_place uniq pos];rfl

end Joint.ModuleSupport.Origin.Incident
