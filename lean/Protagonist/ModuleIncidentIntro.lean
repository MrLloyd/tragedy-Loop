import Protagonist.ModuleIncidentTokens

/-! 出席方只读公告后相邻行。银色子弹本身不增槽，公告末尾没有后缀时沿用后继实际左盘。 -/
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

theorem silver_steady (h : Simple snap "MC.E11" b) : Track.Steady b := by
  rcases h with ⟨_,_,_,run⟩|⟨_,_,_,read⟩
  · exact Track.unaffected run
  unfold Event.Impact.data at read
  exact ⟨Track.column_of (e:=Event.noLoc) read rfl (by rw [Event.noLoc,E.empty,eval.eq_1];rfl),
    Track.column_of (e:=Death.empty) read rfl (by rw [Death.empty,E.empty,eval.eq_1];rfl),
    Track.column_of (e:=.empty .seq placeT) read rfl (by rw [E.empty,eval.eq_1];rfl),
    Track.column_of (e:=.n 0) read rfl (by rw [E.n,eval.eq_1];rfl)⟩

theorem silver_meter (dec : Decoded z g cap i d) (init : Start q (d.json z g) root)
    (k : Keyed d e "MC.E11") (f : From301 d root a e s)
    (act : ActualStep s u n l ms) :
    u.now.lookup "meter" = s.now.lookup "meter" := by
  have before := f.within init.1 (intact_origin dec init)
  obtain ⟨_,_,inside,late⟩ := before.step init.1 act
  by_cases pt : n.node.point = 311
  · obtain ⟨_,_,_,_,_,_,prior,frame⟩ := Frame.before311 (.inr f) init dec act pt
    obtain ⟨_,_,chosen,rows⟩ := simple_batch prior init dec frame k
    obtain ⟨_,_,_,_,_,_,h⟩ := from_step init.1 before.prev act.norm act.lab act.sent
    exact (Track.previous_basis init.1 before.prev h act.ran pt chosen.saved
      (fun x m => silver_steady (rows _ m))).meter
  have no : n.node.point ≠ 312 := fun h => not_triggered dec init k (.inr f) act (.inl h)
  obtain ⟨_,_,_,tr⟩ := act.transit init.1 before.prev
  have good := List.all_eq_true.mp still_graph _ tr.mem
  simp only [stillKeys,List.contains_iff_mem.mpr inside,Bool.not_true,Bool.false_or,
    Bool.and_eq_true,beq_eq_false_iff_ne.mpr late,beq_eq_false_iff_ne.mpr no,
    beq_eq_false_iff_ne.mpr pt] at good
  exact tr.unchanged good.2

theorem silver_read (dec : Decoded z g cap i d) (init : Start q (d.json z g) root)
    (reach : Reach program root t) (mem : e ∈ (observed t q v).events)
    (k : Keyed d e "MC.E11")
    (part : PhaseSection root t v.seat e s u x pre [] middle late)
    (first : Announcement d root u v.seat e s u n l ms env mid raw old post wire)
    (inside : r ∈ e.body) : r.post.meter = r.prior.meter := by
  by_cases panel : r.kind = "盘面"
  · rw [part.body,List.nil_append] at inside
    rcases List.mem_append.mp inside with here|here
    · obtain ⟨xs,ys,eq⟩ := List.append_of_mem here
      obtain ⟨w,z,line,more,left,right,prefixRows,hop,after,cut,back⟩ := part.walk.cut eq
      obtain ⟨n,l,ms,norm,lab,ran,sent,read⟩ := hop.ran
      have stable : Unchanged line := by
        intro y m
        exact part.stable _ (by rw [part.body,List.nil_append,eq,cut]; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ m)))
      have f : From301 d root v.seat e w :=
        ⟨_,_,_,_,_,_,_,_,_,_,_,_,first,prefixRows,stable⟩
      have act : ActualStep w z n l ms := ⟨norm,lab,ran,sent⟩
      have pre := prefixRows.after part.after
      have intact := intact_origin dec init
      have seen := seen_panel (r:=r) init.1 pre norm lab ran sent part.seat intact
        (read ▸ (by simp)) panel
      rw [seen.before,seen.after,(Supplies.reachable init.1 pre part.seat intact).meter,
        (Supplies.reachable init.1 (.extend pre act.edge) part.seat intact).meter,
        gauge,gauge,silver_meter dec init k f act]
    rcases part.ending with ⟨_,rfl,_⟩|⟨_,_,_,_,_,_,_,_,silent,_⟩
    · contradiction
    exact False.elim (silent r here panel)
  exact congrArg Panel.meter ((Track.read_shape init dec reach mem inside).2 panel)

theorem intro_MC (dec : Decoded z g cap i d) (init : Start q (d.json z g) root)
    (reach : Reach program root t) (mem : e ∈ (observed t q v).events)
    (player : v.seat ≠ "J")
    (line : d.ordered.lookup e.date = some (e.code,note,key,actor))
    (mc : z.m = "MC") (yes : e.announced = true) :
    (match e.body.head? with
    | some r => r.post.meter == e.start.prior.meter + gain actor key
    | none => e.exit.isNone || gain actor key == 0) = true := by
  obtain ⟨_,_,_,_,tail,_,_,_,_,_,_,_,_,_,_,_,part,first,rows,same⟩ := event_section init dec reach mem
  have known := head_known init dec first player rows same line mc yes
  cases tail with
  | cons b bs =>
    rw [part.body,List.cons_append,List.cons_append,List.head?_cons]
    exact beq_iff_eq.mpr known
  | nil =>
    change gain actor key = 0 at known
    have k : key = "MC.E11" := by
      unfold gain at known
      split at known
      · contradiction
      split at known
      · contradiction
      split at known
      · exact beq_iff_eq.mp ‹_›
      contradiction
    rw [known,Nat.add_zero]
    have chain := part.entry.chain.cut.2
    have c := (chain.append part.walk.chain).append part.ending.chain
    rw [← part.body] at c
    cases eq : e.body with
    | nil => simp
    | cons b bs =>
      rw [eq] at c
      have start : e.start.post = b.prior := by
        have w := (Contiguous.cut (xs:=[]) (ys:=bs) (r:=b) c).1
        generalize e.start.post = left at w ⊢
        cases w;rfl
      subst key
      have val := silver_read dec init reach mem
        ⟨by decide,.inr ⟨_,_,line⟩⟩ part first (r:=b) (by rw [eq];simp)
      rw [List.head?_cons]
      rw [← start,same] at val
      exact beq_iff_eq.mpr val

end Joint.ModuleSupport.Origin.Incident
