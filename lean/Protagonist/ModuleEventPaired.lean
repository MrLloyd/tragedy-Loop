import Protagonist.ModuleEventStaff

/-! 由 301 的实际中盘建立自白选项与当事序的一一对应。 -/
namespace Joint.ModuleSupport.Origin.Track
open Rule Rule.Agree Rule.Space.Cost Rule.Space.Safety Rule.Machine
  Rule.Deal Rule.Deal.Evidence Rule.Event Rule.Event.Evidence SlotRelation CastStage Real
open Rule.Casting hiding card
set_option maxRecDepth 26000
set_option maxHeartbeats 2400000

variable {q : Query} {r : Seed} {g : Input} {d : Digits} {cap i : Nat}
    {root s u t : State} {n : Normal} {l : Label} {ms : List Message}
    {env : Row} {mid post : Snapshot} {raw wire : V} {old : List Message}
    {lib : Library} {snap : Snapshot} {out input : V} {m k : String} {P : String → Prop}

open Rule.Source Rule.Progress Rule.Space

variable {φ : V → Prop} {expr : E} {rs : List Recipe} {f : Formula}

variable {w z : Row} {j : Nat} {xs : List V} {item : Item} {title note a : String}

theorem zone_at (h : EventAt snap item) (single : item.crowd = false)
    (run : eval lib snap env (.cond meeting byZone nowhere) = .ok out) :
    out = .key "区域" "候场" := by
  have ordinary := h.collective lib env
  rw [single] at ordinary
  have no : eval lib snap env meeting = .ok (.b false) := by
    rw [meeting,both,Death.eval_cond ordinary,if_neg (by decide),E.b,eval.eq_1];rfl
  rw [Death.eval_cond no,if_neg (by decide),nowhere,area,E.key,eval.eq_1] at run
  exact (Except.ok.inj run).symm

theorem by_number (actor : snap.now.lookup "eventActors" = some (.many .seq cardT xs))
    (zone : snap.now.lookup "actorZone" = some (.key "区域" "候场"))
    (run : eval lib snap env (repeatFor directPlan) = .ok out) :
    ∃ ys t, out = .many .seq t ys ∧ ys.length = xs.length := by
  have no : eval lib snap env (Deal.boards.has Event.actorZone) = .ok (.b false) := by
    rw [E.has,eval.eq_5,Deal.boards,eval.eq_1,Event.actorZone,field_now zone]
    change Binary.apply .member Constants.boards (.key "区域" "候场") = _
    simp [Binary.apply,Constants.boards]
  have length : eval lib snap env Event.actors.size = .ok (.n xs.length) :=
    Death.eval_at_un .len (field_now actor)
  rw [repeatFor,Death.eval_cond no,if_neg (by decide),eval.eq_5,length] at run
  obtain ⟨_,h,run⟩ := ok_bind run
  cases h
  obtain ⟨v,_,eq⟩ := ok_bind run
  cases eq
  exact ⟨_,_,rfl,List.length_replicate⟩

theorem from_301 (dec : Decoded r g cap i d) (init : Start q (d.json r g) root)
    (reach : Reach Round.program root s) (norm : normalize Round.program s = .ok (some n))
    (run : execute Round.program s n l = .ok u)
    (mem : n.node ∈ Round.program.nodes)
    (key : n.node.key = "七事件") (point : n.node.point = 301) : Paired g u.now := by
  have rows : n.node ∈ atKey Round.program "七事件" :=
    List.mem_filter.mpr ⟨mem,beq_iff_eq.mpr key⟩
  rw [entry_rows] at rows
  obtain ⟨patch,choice,pre⟩ : n.node.effect.patch = onOccurrence ∧
      ∃ x, n.node.effect.pre = Event.prepare x := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rows
    rcases rows with eq|eq|eq
    · rw [eq] at point; contradiction
    all_goals rw [eq];exact ⟨rfl,_,rfl⟩
  have here : ("eventTracks",repeatFor directPlan) ∈ n.node.effect.patch := by
    rw [patch]; exact List.mem_iff_getElem?.mpr ⟨17,rfl⟩
  obtain ⟨env,_,bind,_⟩ := executed_event run
  obtain ⟨_,mid,_,writes,put,computed,read⟩ := commit_lookup run bind here
  have day : mid.now.lookup "day" = s.now.lookup "day" := by
    refine (install_frame put).2.2 _ (.inl ?_)
    rw [writes_names writes];simpa [Source.prior] using (at_301 mem point).1
  have cal : mid.now.lookup "calendar" = s.now.lookup "calendar" :=
    (install_frame put).2.2 _ (.inr (Invariant.no_config_write _ _ _ (by decide) _))
  obtain ⟨num,title,note,event,a,line,earlier,now⟩ := day_entry init dec reach norm point day cal
  rw [Source.actual_view mem] at computed
  by_cases speech : Confessor event
  case neg => exact .inl ⟨_,read,repeated no_word speech (now.actual _ _) computed⟩
  have single : (Item.mk event a).crowd = false := by rcases speech with h|h <;> rw [h] <;> rfl
  obtain ⟨_,first,held,still⟩ := pre_saved (k:="eventActors") (x:=.call getActors.key choice)
    mem run bind writes put (by rw [pre];exact List.mem_cons_self ..) (by rw [patch];decide)
  obtain ⟨xs,rfl,listed⟩ := stored_names dec init line single earlier first
  obtain ⟨_,test,hz,_⟩ := pre_saved (k:="actorZone") (x:=.cond meeting byZone nowhere)
    mem run bind writes put (by rw [pre];exact List.mem_iff_getElem?.mpr ⟨1,rfl⟩) (by rw [patch];decide)
  rw [zone_at earlier single test] at hz
  have seen : (Source.view mid).now.lookup "eventActors" = mid.now.lookup "eventActors" :=
    visible_lookup (by rfl) _
  have known : (Source.view mid).now.lookup "actorZone" = mid.now.lookup "actorZone" :=
    visible_lookup (by rfl) _
  refine .inr ⟨⟨_,read,repeated (.inl rfl) (.inr speech) (now.actual _ _) computed⟩,
    xs,still,?_,listed⟩
  obtain ⟨ys,_,rfl,size⟩ := by_number (seen.trans held) (known.trans hz) computed
  rw [Width,Invariant.items,read];exact size

end Joint.ModuleSupport.Origin.Track
