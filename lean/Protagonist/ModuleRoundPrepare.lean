import Protagonist.ModuleRoundWill

/-! 无黑猫时，遗言的首段保存在每一条实际当事轨上。
    临时工及替身分别通过，教主的第二遍并不取代第一遍。 -/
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
open Origin.Track
variable {title key actor note : String} {out : V}


/-- true 表示银色子弹，false 表示遗言。只共用首段为非空定值的构造。 -/
def directKey (silver : Bool) (k : String) := if silver then k = "MC.E11" else Will k

variable {silver : Bool}
def firstFixed (silver : Bool) (x : V) := ∃ k xs, directKey silver k ∧ x = Event.planV ((k,0)::xs)
def Primed (silver : Bool) (r : Row) := ∃ ys, r.lookup "eventTracks" = some (.many .seq Event.planT ys) ∧
  ys ≠ [] ∧ ∀ y ∈ ys, firstFixed silver y

theorem schedule_exact (will : directKey silver key)
    (read : eval program.library snap env Event.actual = .ok (.key "事件" key))
    (run : eval program.library snap env (Event.plan Event.actual) = .ok out) :
    out = Event.planV [(key,0)] := by
  obtain ⟨_,arg,body⟩ := Event.Bound.call_result actual_links.2.2.2 run
  cases Except.ok.inj (read.symm.trans arg)
  have q : Event.query key = [(key,0)] := by
    cases silver
    · rcases will with h|h <;> rw [h] <;> rfl
    · change key = "MC.E11" at will; rw [will];rfl
  have result := Except.ok.inj (body.symm.trans (Event.plans_exact _ _ key))
  rwa [q] at result

theorem first_cell (will : directKey silver key)
    (read : eval program.library snap env Event.actual = .ok (.key "事件" key))
    (clean : eval program.library snap env Event.cat = .ok (.b false))
    (run : eval program.library snap env Event.directPlan = .ok out) : firstFixed silver out := by
  rw [Event.directPlan,Death.eval_cond clean,if_neg (by decide)] at run
  rcases Event.Bound.cond_result run with twice|once
  · obtain ⟨_,_,left,right,done⟩ := Event.Bound.bin_result twice
    rw [schedule_exact will read left,schedule_exact will read right] at done
    cases done
    exact ⟨key,[(key,0)],will,rfl⟩
  · exact ⟨key,[],will,schedule_exact will read once⟩

theorem every_track (will : directKey silver key)
    (read : eval program.library snap env Event.actual = .ok (.key "事件" key))
    (clean : eval program.library snap env Event.cat = .ok (.b false))
    (run : eval program.library snap env (Event.repeatFor Event.directPlan) = .ok out) :
    ∃ ys, out = .many .seq Event.planT ys ∧ ∀ y ∈ ys, firstFixed silver y := by
  rcases Event.Bound.cond_result run with board|cards
  · obtain ⟨_,h,rfl⟩ := Event.Bound.one_result board
    obtain ⟨k,xs,b,rfl⟩ := first_cell will read clean h
    exact ⟨_,rfl,fun v m => ⟨k,xs,b,List.mem_singleton.mp m⟩⟩
  · obtain ⟨n,_,_,h,result⟩ := Event.Bound.bin_result cards
    obtain ⟨k,xs,b,rfl⟩ := first_cell will read clean h
    cases n <;> try contradiction
    cases result
    exact ⟨_,rfl,fun v m => ⟨k,xs,b,(List.mem_replicate.mp m).2⟩⟩

theorem first_ready (dec : Decoded z g cap i d) (init : Start q (d.json z g) root)
    (h : Announcement d root t a e s u n l ms env mid raw old post wire)
    (mode : z.m = "AHR" ∨ z.m = "LL") (title : e.code = "遗言")
    (yes : e.announced = true) (clean : "黑猫" ∉ g.names)
    (line : d.ordered.lookup e.date = some (e.code,note,key,actor)) :
    Primed false u.now := by
  obtain ⟨entered,byName⟩ := actor_domain dec line
  rw [title] at entered
  have will := commanded mode entered
  have single : (Item.mk key actor).crowd = false := by rcases will with eq|eq <;> rw [eq] <;> rfl
  rw [if_neg (by simp [single])] at byName
  have other : actor ≠ "黑猫" := by intro eq; exact clean (eq ▸ byName)
  obtain ⟨before,now⟩ := h.item line
  have noCat : eval program.library (Rule.Source.view mid) env Event.cat = .ok (.b false) := by
    rw [Event.cat,cmp (now.card (actor_names dec init line single).1 _ _)
      (show eval program.library (Rule.Source.view mid) env (Casting.card "黑猫") =
        .ok (.key "卡" "黑猫") by rw [Casting.card,E.key,eval.eq_1];rfl)]
    simp [other]
  obtain ⟨xs,actors,zone⟩ := will_people dec init h.step h.point line before will
  obtain ⟨_,run,read⟩ := will_tracks h.step h.point h.edge
  obtain ⟨ys,rfl,origins⟩ := every_track (silver:=false) will (now.actual _ _) noCat run
  obtain ⟨ws,_,eq,size⟩ := by_number actors zone run
  cases eq
  refine ⟨ys,read,?_,origins⟩
  intro empty
  rw [empty,List.length_nil] at size
  have none := List.length_eq_zero_iff.mp size.symm
  have flag := h.actual
  rw [passed_exact actors zone,none,yes] at flag
  cases flag


end Joint.ModuleSupport.Delta.StartRound
