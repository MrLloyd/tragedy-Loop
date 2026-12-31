import Protagonist.ModuleIncidentAligned

/-! 按公开封锁参数反查实位。无有效虚位时只能是当事者的实际区域，存在虚位则必须有仙人或真实双胞胎。 -/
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
variable {b y w : V} {gate : E} {dest : Exit} {items : List KeyImpact.Item}
  {zone : String} {args : List String} {ix : Nat}

theorem board_has {arg : E} (h : eval lib snap env (boards.has arg) = .ok (.b true)) :
    ∃ z ∈ boardNames, eval lib snap env arg = .ok (.key "区域" z) := by
  have all : eval lib snap env Deal.boards =
      .ok (.many .seq areaT (boardNames.map (V.key "区域"))) := by rw [Deal.boards,eval.eq_1];rfl
  rw [E.has,eval.eq_5,all] at h
  obtain ⟨_,first,more⟩ := ok_bind h
  cases first
  obtain ⟨_,read,val⟩ := ok_bind more
  rw [Binary.apply] at val
  obtain ⟨z,inside,rfl⟩ := List.mem_map.mp (List.contains_iff_mem.mp (V.b.inj (Except.ok.inj val)))
  exact ⟨_,inside,read⟩

theorem block_message (read : eval lib snap env (simpleEffect "MC.E6").messages = .ok b)
    (posted : Has (report y w) b) (names : Machine.keys "文本" w = .ok args) :
    ∃ z ∈ boardNames, eval lib snap env Event.zoneNow = .ok (.key "区域" z) ∧ args = [z] := by
  change eval lib snap env blockMessages = _ at read
  rcases or_cond read with ⟨on,run⟩|⟨_,none⟩
  · obtain ⟨z,inside,val⟩ := board_has (checked_both on).2
    have ordered : eval lib snap env (Deal.fields [text zoneNow]) =
        .ok (.many .seq Casting.textT [.key "文本" z]) := by
      rw [Deal.fields,List.foldr_cons,List.foldr_nil,E.cat,E.one,text,eval.eq_5,eval.eq_4,
        eval.eq_4,val,E.empty,eval.eq_1];rfl
    rw [Death.announce,E.one,E.pair,E.pair,eval.eq_4,eval.eq_5,Death.everyone,eval.eq_1,
      eval.eq_5,E.key,eval.eq_1,ordered] at run
    cases run
    obtain ⟨_,_,_,eq,mem⟩ := posted
    cases eq
    cases List.mem_singleton.mp mem
    exact ⟨_,inside,val,(Except.ok.inj names).symm⟩
  rw [Event.noMessages,E.empty,eval.eq_1] at none;cases none
  obtain ⟨_,_,_,eq,mem⟩ := posted
  cases eq;contradiction

theorem physical (before : Track.Before root s t n l env gate dest)
    (init : Start q (d.json z g) root) (dec : Decoded z g cap i d)
    (seat : a ∈ who) (f : From301 d root a e s)
    (line : d.ordered.lookup e.date = some (e.code,note,"MC.E6",actor))
    (index : ix < Track.Width (Source.view (snapshot s)).now)
    (inside : zone ∈ boardNames)
    (read : eval (simpleLib "MC.E6") (Source.view (snapshot s)) (Track.args ix) Event.zoneNow =
      .ok (.key "区域" zone))
    (absent : s.now.lookup "virtual" = some (Death.coords [])) :
    ∃ name ∈ (Item.mk "MC.E6" actor).names, e.start.prior.zone name = zone := by
  obtain ⟨name,mem,_,person⟩ := f.participant init dec line rfl index
  obtain ⟨_,_,_,_,stored,_⟩ := f.people init dec line rfl
  have nowhere : eval (simpleLib "MC.E6") (Source.view (snapshot s)) (Track.args ix) actorZone =
      .ok (.key "区域" "候场") :=
    field_now ((visible_lookup (by rfl) _).trans stored)
  have no : zone ≠ "候场" := fun eq => (by decide : "候场" ∉ boardNames) (eq ▸ inside)
  rcases Event.Bound.cond_result read with board|actual
  · exact False.elim (no (V.key.inj (Except.ok.inj (board.symm.trans nowhere))).2)
  rcases Event.Bound.cond_result actual with looked|out
  · have empty : eval (simpleLib "MC.E6") (Source.view (snapshot s)) (Track.args ix) (Casting.f "virtual") =
        .ok (Death.coords []) := field_now ((visible_lookup (by rfl) _).trans absent)
    have pos := (before.board dec init seat).region (k:="实区") (by decide) (by decide) person
    rw [Deal.lookup,Deal.atArea,Death.eval_at_fold empty pos] at looked
    have eq : (Received s a).zone name = zone := (V.key.inj (Except.ok.inj looked)).2
    have same := anchored dec init seat (key:="MC.E6") ⟨by decide,.inr ⟨_,_,line⟩⟩ before f
    exact ⟨_,mem,(same.1 name).symm.trans eq⟩
  rw [Event.nowhere,area,E.key,eval.eq_1] at out
  exact False.elim (no (V.key.inj (Except.ok.inj out)).2.symm)

theorem block_zone (dec : Decoded z g cap i d) (init : Start q (d.json z g) root)
    (loaded : ∃ p, Make.loadSlots z.m p = .ok g.p)
    (reach : Reach program root t) (mem : e ∈ (observed t q v).events)
    (line : d.ordered.lookup e.date = some (e.code,note,"MC.E6",actor))
    (inside : r ∈ e.body) (kind : r.kind = "封锁") :
    (r.msg.2.any fun zone => (Item.mk "MC.E6" actor).names.any fun name =>
      name == "仙人" || (exactScope z g d).possible e.start.prior name "双胞胎" ||
      e.start.prior.zone name == zone) = true := by
  obtain ⟨s,_,_,_,_,_,_,_,_,_,_,before,f,seat,_,index,read,posted,args⟩ :=
    block_source dec init reach mem inside kind (key:="MC.E6") ⟨by decide,.inr ⟨_,_,line⟩⟩
  obtain ⟨zone,valid,seen,names⟩ := block_message read posted args
  rw [names]
  apply List.any_eq_true.mpr
  refine ⟨zone,List.mem_singleton_self _,List.any_eq_true.mpr ?_⟩
  obtain ⟨_,get,ty⟩ := (Invariant.reachable_layout init.1 before.prev).1.1 "virtual" _ rfl
  obtain ⟨_,rfl,all⟩ := typed_many ty
  obtain ⟨ov,rfl⟩ := Real.coord_rows all
  cases ov with
  | nil =>
    obtain ⟨name,m,eq⟩ := physical before init dec seat f line index valid seen get
    exact ⟨_,m,Bool.or_eq_true_iff.mpr (.inr (beq_iff_eq.mpr eq))⟩
  | cons x xs =>
    obtain ⟨name,face⟩ := Track.virtual_at (ov:=x::xs) dec init loaded before f line rfl get
      x List.mem_cons_self
    refine ⟨_,name,Bool.or_eq_true_iff.mpr (.inl (Bool.or_eq_true_iff.mpr ?_))⟩
    rcases face with elf|twin
    · exact .inl (beq_iff_eq.mpr elf)
    right
    rw [Scope.possible,Origins.slot_one (Real.cast dec init) ((actor_names dec init line rfl).2 _ name)]
    exact List.any_eq_true.mpr ⟨_,List.mem_singleton_self _,beq_iff_eq.mpr (twin _)⟩

end Joint.ModuleSupport.Origin.Incident
