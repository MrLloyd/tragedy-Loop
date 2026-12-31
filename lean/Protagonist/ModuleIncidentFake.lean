import Protagonist.ModuleIncidentOrigin

/-! 伪造事件的主死须来自实际 310 中一条通过初区检查的真轨。 -/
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

open Rule.Event Rule.Source Rule.Agree
variable {gate : E} {dest : Exit} {ix : Nat} {zone : String}

theorem fake_actual (dec : Decoded z g cap i d) (init : Start q (d.json z g) root)
    (before : Track.Before root s u n l env gate dest) (f : From301 d root a e s)
    (line : d.ordered.lookup e.date = some (e.code,note,"MZ.E3",actor))
    (hero : TargetHero u.now) :
    ∃ ix, ix < Track.Width (Source.view (snapshot s)).now ∧
      eval (simpleLib "MZ.E3") (Source.view (snapshot s)) (Track.args ix) fakeCheck = .ok (.b true) := by
  apply Classical.byContradiction
  intro no
  obtain ⟨_,vs,chosen,rows⟩ := simple_batch before init dec f (key:="MZ.E3") ⟨by decide,.inr ⟨_,_,line⟩⟩
  have steady : ∀ b ∈ vs, Track.Steady b := by
    intro b h
    rcases rows b h with ⟨_,_,_,run⟩|⟨_,ix,index,read⟩
    · exact Track.unaffected run
    unfold Event.Impact.data at read
    obtain ⟨_,made,_⟩ := KeyImpact.evaluate_field (i:=3) (e:=Event.whenLoss fakeCheck) read rfl
    rcases or_cond made with ⟨hit,_⟩|⟨miss,_⟩
    · exact False.elim (no ⟨_,index,hit⟩)
    have nil : eval (simpleLib "MZ.E3") (Source.view (snapshot s)) (Track.args ix)
        (Event.whenLoss fakeCheck) = .ok (.many .bag Death.requestTy []) := by
      rw [Event.whenLoss,Death.eval_cond miss,if_neg (by decide),Death.empty,E.empty,eval.eq_1];rfl
    exact ⟨Track.column_of (e:=Event.noLoc) read rfl (by rw [Event.noLoc,E.empty,eval.eq_1];rfl),
      Track.column_of read rfl nil,
      Track.column_of (e:=.empty .seq placeT) read rfl (by rw [E.empty,eval.eq_1];rfl),
      Track.column_of (e:=.n 0) read rfl (by rw [E.n,eval.eq_1];rfl)⟩
  obtain ⟨_,hi,id⟩ := before.key
  have patch := (choice_data before.actual.mem id hi).2.1
  have none := chosen.lookup before (k:="deathRequests")
    (by rw [patch];exact List.mem_iff_getElem?.mpr ⟨9,rfl⟩) (Track.no_kills chosen.selected steady)
  obtain ⟨_,member⟩ := hero
  rw [Invariant.items,none] at member
  contradiction

theorem from_cycle (dec : Decoded z g cap i d) (init : Start q (d.json z g) root)
    (f : From301 d root a e s) : e.start.prior.cycle = loopN s := by
  obtain ⟨s₀,u₀,n₀,l₀,ms₀,_,_,_,_,_,_,head,_,keep⟩ := f.source init dec
  have time := (received_time init.1 (Finale.initial_control init.1).1 head.pre head.seat
    (intact_origin dec init)).1
  have stable : program.nodes.all (fun n => n.point != 301 || stableField n "loop") = true := by
    decide +kernel
  have ctrl := List.all_eq_true.mp stable _ head.step.node
  rw [head.point,bne_self_eq_false,Bool.false_or] at ctrl
  rw [head.prior,loopN,Invariant.nat,keep.same "loop" (by decide),kept_field head.edge ctrl,time]

theorem fake_zone (dec : Decoded z g cap i d) (init : Start q (d.json z g) root)
    (before : Track.Before root s u n l env gate dest) (f : From301 d root v.seat e s)
    (line : d.ordered.lookup e.date = some (e.code,note,"MZ.E3",actor))
    (index : ix < Track.Width (Source.view (snapshot s)).now)
    (seat : v.seat ∈ who) (rest : Reach program s t) (other : q.header.m ≠ "FS")
    (read : (observed t q v).initialArea e.start.prior.cycle actor = some zone) :
    eval (simpleLib "MZ.E3") (Source.view (snapshot s)) (Track.args ix)
      (Dusk.origin Event.actor) = .ok (.key "区域" zone) := by
  obtain ⟨name,selected,listed,arg⟩ := f.participant init dec line rfl index
  have listedActor : actor ∈ g.names := (actor_domain dec line).2
  have hidden : actor ≠ "临时工？" := by
    intro eq;exact (Real.cast dec init).hidden (eq ▸ listedActor)
  have eq : Real.host name = actor := by
    by_cases both : actor = "临时工"
    · subst actor
      change name ∈ ["临时工","临时工？"] at selected
      simp at selected
      rcases selected with rfl|rfl <;> rfl
    simp [Item.names,both] at selected
    subst name
    simp [Real.host,hidden]
  have named : Real.host name ∈ d.ns := (CastWire.reordered dec).symm.subset listed
  have beyond : ∀ k ∈ Track.selections, k ∉ StartRound.outside := by decide +kernel
  obtain ⟨start,_,_,_,_,_,h⟩ := StartRound.during init.1 (intact_origin dec init) seat
    before.prev before.actual.pc (beyond _ before.chosen)
  obtain ⟨initial,_,chosen⟩ := InitialZone.chosen dec init h.prev h.beginAt named
  have hand : (Source.view (snapshot s)).now.lookup "henchman" = start.now.lookup "henchman" :=
    (visible_lookup (by rfl) _).trans (InitialZone.hand_unchanged h init)
  have origin := read_origin (StartRound.stage_fields dec init before.prev) arg named hand chosen
  rw [from_cycle dec init f,← eq] at read
  have actual := InitialZone.locate_initial h dec init seat rest other named read
  rw [InitialZone.found,InitialZone.hand_unchanged h init] at actual
  have were : zone = initial := actual.symm.trans (InitialZone.assigned chosen)
  rw [were]
  exact origin

theorem fake_true (dec : Decoded z g cap i d) (init : Start q (d.json z g) root)
    (reach : Reach program root t) (mem : e ∈ (observed t q v).events)
    (other : q.header.m ≠ "FS")
    (line : d.ordered.lookup e.date = some (e.code,note,key,actor)) :
    Origins.FakeOK (observed t q v) (exactScope z g d) e ⟨key,actor⟩ := by
  unfold Origins.FakeOK
  split
  · trivial
  rename_i active
  simp only [show (exactScope z g d).m = z.m from rfl,Bool.or_eq_true,bne_iff_ne,
    Bool.not_eq_true',not_or,Bool.not_eq_false] at active
  obtain ⟨mz,notice⟩ := active
  have mz := Classical.byContradiction mz
  by_cases tag : key = "MZ.E3"
  · subst key
    right
    change Option.all (fun z => Make.boards.contains z && decide (2 ≤ e.start.prior.areaPlot g.p.y z))
      ((observed t q v).initialArea e.start.prior.cycle actor) = true
    cases read : (observed t q v).initialArea e.start.prior.cycle actor with
    | none => rfl
    | some zone =>
      obtain ⟨r,inside,kind⟩ := List.any_eq_true.mp notice
      obtain ⟨s,u,n,l,env,gate,dest,before,f,hero,seat,rest,_⟩ :=
        hero_path dec init reach mem inside (beq_iff_eq.mp kind) (by rw [mz]; decide)
      obtain ⟨ix,index,trigger⟩ := fake_actual dec init before f line hero
      have origin := fake_zone dec init before f line index seat rest other read
      obtain ⟨on,high⟩ := checked_both trigger
      obtain ⟨_,valid,atZone⟩ := board_has on
      cases (V.key.inj (Except.ok.inj (origin.symm.trans atZone))).2
      have links : Real.LinkedPlot (simpleLib "MZ.E3") := ⟨⟨_,_,rfl,rfl,rfl⟩,⟨_,_,rfl,rfl,rfl⟩,_,rfl⟩
      have shown := (before.board dec init seat).area_plot dec init before.prev
        ⟨visible_lookup (by rfl) _,visible_lookup (by rfl) _⟩ links valid origin
      rw [le,Event.areaPlot,eval.eq_5,E.n,eval.eq_1,shown] at high
      have paid : 2 ≤ (Received s v.seat).areaPlot g.p.y zone :=
        of_decide_eq_true (V.b.inj (Except.ok.inj high))
      have same := anchored dec init seat (key:="MZ.E3") ⟨by decide,.inr ⟨_,_,line⟩⟩ before f
      have notll : g.p.y ≠ "LL.R2" := by
        intro bad
        obtain ⟨_,entry⟩ := (sides_actual dec init).main
        rw [mz,bad] at entry
        let test : V → Bool := fun
          | .pair (.key _ m) (.pair (.key _ k) _) => m != "MZ" || k != "LL.R2"
          | _ => true
        have all : (Rule.Progress.items Constants.rules).all test := by decide +kernel
        exact Bool.false_ne_true (List.all_eq_true.mp all _ entry)
      refine Bool.and_eq_true_iff.mpr ⟨List.contains_iff_mem.mpr valid,decide_eq_true ?_⟩
      simpa [Panel.areaPlot,notll,same.2] using paid
  · exact .inl tag

end Joint.ModuleSupport.Origin.Incident
