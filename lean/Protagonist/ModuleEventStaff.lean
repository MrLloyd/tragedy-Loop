import Protagonist.ModuleEventWidth

/-! 301 正文的事件键、所选事件角色与复制段数都是同一个合法日期的
    实参。非群体事件不会走按版图生成单独一轨的路径。 -/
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

theorem pre_saved {before : Row} {x : E}
    (mem : n.node ∈ Round.program.nodes) (run : execute Round.program s n l = .ok u)
    (bound : bindValues n.binding l.values = .ok env)
    (write : writesAt Round.program n.node (snapshot s) (env ++ n.env) n.node.effect.pre = .ok before)
    (put : install Round.program.schema n.node.point (snapshot s) before = .ok mid)
    (used : (k,x) ∈ n.node.effect.pre) (still : k ∉ n.node.effect.patch.map Prod.fst) :
    ∃ v, eval Round.program.library (Source.view (snapshot s)) (env ++ n.env) x = .ok v ∧
      mid.now.lookup k = some v ∧ u.now.lookup k = some v := by
  obtain ⟨v,read,inside⟩ := written_eval write used
  have saved := install_present put inside
  have hold : u.now.lookup k = mid.now.lookup k := by
    unfold execute at run
    rw [bound] at run
    obtain ⟨_,e,run⟩ := ok_bind run
    cases e
    obtain ⟨⟨_,_⟩,patch,run⟩ := ok_bind run
    obtain ⟨_,_,run⟩ := ok_bind run
    obtain ⟨⟨_,_⟩,_,run⟩ := ok_bind run
    obtain ⟨_,_,run⟩ := ok_bind run
    obtain ⟨_,_,run⟩ := ok_bind run
    obtain ⟨_,_,run⟩ := ok_bind run
    cases run
    unfold executePatch at patch
    obtain ⟨_,e,patch⟩ := ok_bind patch
    cases Except.ok.inj (write.symm.trans e)
    obtain ⟨_,e,patch⟩ := ok_bind patch
    cases Except.ok.inj (put.symm.trans e)
    obtain ⟨_,_,patch⟩ := ok_bind patch
    obtain ⟨_,writes,patch⟩ := ok_bind patch
    obtain ⟨_,installed,patch⟩ := ok_bind patch
    cases patch
    exact (install_frame installed).2.2 k (.inl (by rw [writes_names writes]; exact still))
  rw [Source.actual_view mem] at read
  exact ⟨v,read,saved,hold.trans saved⟩

theorem day_entry (init : Start q (d.json r g) root) (dec : Decoded r g cap i d)
    (reach : Reach Round.program root s) (norm : normalize Round.program s = .ok (some n))
    (pos : n.node.point = 301)
    (same : mid.now.lookup "day" = s.now.lookup "day")
    (cal : mid.now.lookup "calendar" = s.now.lookup "calendar") :
    ∃ num title note key a, d.ordered.lookup num = some (title,note,key,a) ∧
      EventAt (Source.view (snapshot s)) ⟨key,a⟩ ∧ EventAt (Source.view mid) ⟨key,a⟩ := by
  obtain ⟨date,hit,ne⟩ := actual_day init dec reach norm pos
  obtain ⟨⟨num,title,note,key,actor⟩,tail,eq⟩ := List.exists_cons_of_ne_nil ne
  have mem := List.mem_filter.mp (show (num,title,note,key,actor) ∈ todayRows d.ordered date from
    by rw [eq];simp)
  have matchDay : num = date := beq_iff_eq.mp mem.2
  subst num
  have line : d.ordered.lookup date = some (title,note,key,actor) := Calendar.read_back mem.1
  have dg : grant Round.program.schema 310 .now "day" = some .nat := by rfl
  have cg : grant Round.program.schema 310 .now "calendar" = some (seqT dayT) := by rfl
  have atState {w : Snapshot} (read : w.now.lookup "day" = some (.n date))
      (days : w.now.lookup "calendar" = some (.many .seq dayT (d.ordered.map day))) :
      EventAt (Source.view w) ⟨key,actor⟩ := by
    have dnow : (Source.view w).now.lookup "day" = some (.n date) := (visible_lookup dg _).trans read
    have cnow : (Source.view w).now.lookup "calendar" = some (.many .seq dayT (d.ordered.map day)) :=
      (visible_lookup cg _).trans days
    constructor <;> intro lib env <;>
      simp only [Event.actual,Event.named,dayEvent,dayActor,E.first,E.second,eval.eq_4,
        exact_today dnow cnow line] <;> rfl
  exact ⟨_,_,_,_,_,line,atState hit (held_calendar init dec reach),
    atState (same.trans hit) (cal.trans (held_calendar init dec reach))⟩

theorem stored_names (dec : Decoded r g cap i d) (init : Start q (d.json r g) root)
    (line : d.ordered.lookup j = some (title,note,k,a))
    (ordinary : (Item.mk k a).crowd = false)
    (today : EventAt snap ⟨k,a⟩)
    (called : eval Round.program.library snap env (.call getActors.key expr) = .ok out) :
    ∃ xs, out = .many .seq cardT xs ∧ Names g xs := by
  let e : Section := ⟨⟨0,{ day := j },("",[title]),{}⟩,[],none⟩
  obtain ⟨name,hosts⟩ := actor_names (e := e) dec init line ordinary
  obtain ⟨choice,_,run⟩ := called_value at_actors called
  have h := today.collective actorLib [("区域",choice)]
  rw [ordinary] at h
  change eval actorLib snap [("区域",choice)] (E.cond (crowd Event.actual) noItems candidates) = _ at run
  rw [Death.eval_cond h,if_neg (by decide)] at run
  unfold candidates at run
  obtain ⟨_,_,xs,_,rfl,_⟩ := Ledger.keep_sublist run
  refine ⟨_,rfl,?_⟩
  intro val mem
  obtain ⟨inside,_⟩ := (kept (today.multiple name _ _) (by decide) run (item := val)).mp (has_many.mpr mem)
  obtain ⟨b,hit,rfl⟩ := List.mem_map.mp inside
  exact ⟨b,rfl,hosts _ hit⟩

end Joint.ModuleSupport.Origin.Track
