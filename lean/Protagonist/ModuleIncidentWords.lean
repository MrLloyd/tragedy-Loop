import Protagonist.ModuleIncidentHosts

/-! 自白只公布同一次 310 实际当事者。空段、伪造和自白都不能经由 312 再产生一条揭示。 -/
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
variable {b : V} {gate : E} {dest : Exit}

theorem words_quiet (dec : Decoded z g cap i d) (init : Start q (d.json z g) root)
    (line : d.ordered.lookup e.date = some (e.code,note,key,actor))
    (word : Track.Confessor key) (f : Frame d root a e s n)
    (act : ActualStep s u n l ms) (pt : n.node.point = 312) : False := by
  obtain ⟨_,_,_,_,_,_,hop,point,prior,started,_⟩ := f.before312 init dec act (.inl pt)
  obtain ⟨_,_,_,_,_,_,before,frame⟩ := Frame.before311 (.inr prior) init dec hop point
  have held := frame.stored init dec line Track.no_delegates (.inl rfl) (.inr word)
  obtain ⟨_,_,chosen,rows⟩ := batch before init held (.inl rfl)
    (by unfold Track.Words Track.Confessor; decide) Track.still_empty (Track.still_accept _)
  obtain ⟨j,hi,id⟩ := before.key
  have patch := (choice_data before.actual.mem id hi).2.1
  exact started.nonempty (chosen.lookup before
    (by rw [patch];exact List.mem_iff_getElem?.mpr ⟨9,rfl⟩) (Track.no_kills chosen.selected rows))

theorem for_reveal (dec : Decoded z g cap i d) (init : Start q (d.json z g) root)
    (reach : Reach program root t) (mem : e ∈ (observed t q v).events)
    (inside : r ∈ e.body) (kind : r.kind = "揭示")
    (unavailable : ∀ {s u n l ms}, Frame d root v.seat e s n →
      ActualStep s u n l ms → n.node.point = 312 → False) :
    ∃ s u n l env gate dest p, Track.Before root s u n l env gate dest ∧
      From301 d root v.seat e s ∧ KeyImpact.Frozen u p ∧ v.seat ∈ who ∧
      r.msg = ("揭示",[p.1,p.2]) := by
  obtain ⟨s,u,n,l,ms,pre,act,pos,_,seat,f⟩ := rewind init dec reach mem inside
  obtain ⟨_,_,_,_,_,_,h⟩ := from_step init.1 pre act.norm act.lab act.sent
  obtain ⟨allowed,m,hit,_,k,msg⟩ := Tagged.receipt init.1 pre h pos (by
    rw [Action.relevant,show r.msg.1 = "揭示" from kind]; rfl)
  rw [kind] at allowed k
  have possible : ∀ p ∈ points, Tagged.allowed p "揭示" = true → p = 311 ∨ p = 312 :=
    by decide +kernel
  have pt := (possible _ (f.point init.1 (intact_origin dec init) act) allowed).resolve_right
    (unavailable f act)
  obtain ⟨p,frozen,rfl⟩ := KeyImpact.frozen_notice init.1 pre h
    (Invariant.reachable_layout init.1 pre).1 pt hit k
  obtain ⟨_,_,_,_,_,_,before,frame⟩ := f.before311 init dec act pt
  exact ⟨_,_,_,_,_,_,_,_,before,frame,frozen,seat,msg.symm⟩

theorem no_reveal (dec : Decoded z g cap i d) (init : Start q (d.json z g) root)
    (reach : Reach program root t) (mem : e ∈ (observed t q v).events)
    (k : Keyed d e key) : e.has "揭示" = false := by
  rw [Bool.eq_false_iff]
  intro entry
  obtain ⟨r,inside,kind⟩ := List.any_eq_true.mp entry
  obtain ⟨s,u,_,_,_,_,_,p,before,f,held,_,_⟩ := for_reveal dec init reach mem inside
    (beq_iff_eq.mp kind) (fun frame act pt => not_triggered dec init k frame act (.inl pt))
  have stored : Track.Stored Track.NoWord s.now := by
    have no : ∀ j ∈ simpleKeys, Track.NoWord j := by
      unfold Track.NoWord Track.Confessor; decide
    rcases k.2 with ⟨_,_,_,line⟩|⟨_,_,line⟩
    · exact f.black init dec line Track.no_calls Track.no_word
    exact f.stored init dec line Track.no_calls Track.no_word (no _ k.1)
  obtain ⟨_,forbidden,word,_⟩ := before.confessed init stored Track.no_word held
  exact forbidden word

theorem by_confession (dec : Decoded z g cap i d) (init : Start q (d.json z g) root)
    (reach : Reach program root t) (mem : e ∈ (observed t q v).events)
    (line : d.ordered.lookup e.date = some (e.code,note,key,actor))
    (word : Track.Confessor key) (inside : r ∈ e.body) (kind : r.kind = "揭示") :
    r.msg.2.head?.any (Item.mk key actor).names.contains = true := by
  obtain ⟨s,u,_,_,_,_,_,p,before,f,held,seat,msg⟩ := for_reveal dec init reach mem inside kind
    (fun frame act pt => words_quiet dec init line word frame act pt)
  have scope := f.stored init dec line Track.no_delegates (.inl rfl) (.inr word)
  obtain ⟨_,_,_,j,_,_,_,index,read,hit,actual⟩ := before.confessed init scope (.inl rfl) held
  have single : (Item.mk key actor).crowd = false := by rcases word with rfl|rfl <;> rfl
  obtain ⟨name,chosen,listed,call⟩ := f.named_actor init dec line single index
  have player : Track.Player g (Source.view (snapshot s)) j name :=
    ⟨listed,fun {_} pos => call _ _ pos⟩
  have same := (Track.current_or_fake dec init before.prev (before.board dec init seat)
    player read hit actual).1
  rw [msg,same]
  exact List.contains_iff_mem.mpr chosen

end Joint.ModuleSupport.Origin.Incident
