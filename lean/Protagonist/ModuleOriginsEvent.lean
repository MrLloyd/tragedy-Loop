import Protagonist.ModuleOriginsActor

/-! 逐项读取真实日历、同批旧盘和当前面。公告、死亡批、死时、
    愚者与轮末的检查各自保留原时序和未发布的分支。 -/
namespace Joint.ModuleSupport.Origins
open Rule CastStage SlotRelation Support

def At (p : Scope) (a : String) (pred : Slot → Bool) :=
  ∃ x, (p.options a).head? = some x ∧ pred x = true

def BatchOK (p : Scope) (r : Read) (t : Item) : Prop :=
  (if t.area?.isSome then ∀ a ∈ r.prior.living,
       At p a (fun x => areaRead p r t a (p.current r.prior a x))
   else True) ∧
  ∀ a, Affected r a → At p a (fun x => !p.immune r.prior a (p.current r.prior a x))

def cleared (r : Read) : List String :=
  r.prior.counters.filterMap fun ((a,k),n) =>
    if k == "不安" && r.post.count a k < n then some a else none

def FoolOK (p : Scope) (e : Section) (t : Item) : Prop :=
  if p.m != "MC" then True else
    ∀ r ∈ e.body, ∀ a ∈ cleared r, e.announced = true ∧ a ∈ t.names ∧ r.post.count a "不安" = 0 ∧
      At p a (fun x => p.current r.prior a x == "愚者")

def FailureOK (p : Scope) (e : Section) : Prop :=
  if e.has "失败" then Selected (deaths p e)
  else if e.exit.isSome && !(e.has "主人公死亡") then ¬Selected (deaths p e) else True

def FakeOK (c : Context) (p : Scope) (e : Section) (t : Item) : Prop :=
  if p.m != "MZ" || !(e.has "主人公死亡") then True else
    t.key ≠ "MZ.E3" ∨ ((c.initialArea e.start.prior.cycle t.actor).all fun z =>
      Make.boards.contains z && 2 ≤ e.start.prior.areaPlot p.plan.y z) = true

def EventOK (c : Context) (p : Scope) (e : Section) (t : Item) : Prop :=
  (((opening p e t = true ∧ ∀ r, InBatch e r → BatchOK p r t) ∧ FailureOK p e) ∧
    FoolOK p e t) ∧ FakeOK c p e t

def FriendsOK (p : Scope) (s : Section) : Prop :=
  if s.exit.isNone then True else
    ∀ a ∈ s.start.post.dead, At p a fun x =>
      (p.current s.start.post a x == "亲友") == (s.body.any fun r => r.msg == ("揭示",[a,"亲友"]))

def EndOK (c : Context) (p : Scope) (s : Section) : Prop :=
  let b := s.start.post
  let old := !(c.prior s "失败").isEmpty && (c.prior s "主人公死亡").isEmpty
  let reported := s.has "失败"
  FriendsOK p s ∧
    if old || (!reported && s.exit.isNone) then True else
    match actualY c p b with
    | none => True
    | some y =>
      let bomb := ["BTX.R2","BTX+.R2","WM.R2","LL.R3"].contains y
      let unknown := bomb && p.names.any fun a => (c.initialArea b.cycle a).isNone
      if reported && unknown then True
      else reported = true ↔ publicLoss c p s y = true ∨ Selected (individualLoss c p b y)

variable {c : Context} {p : Scope} {e : Section} {t : Item} {r : Read} {σ : Value}
    {a key actor note : String} {s : Seed} {g : Input} {d : Digits}

theorem at_slot (cast : Real.Cast s g d) (mem : Real.host a ∈ g.names) {f : Slot → Bool} :
    At (exactScope s g d) a f ↔ f (Real.slot g d a) = true := by
  simp [At,slot_one cast mem]

theorem at_read (ρ : Value) (p : Scope) (a : String) (f : Slot → Bool) :
    (exactValue ρ (p.axis a).1 ∈ (p.axis a).2 ∧
       (p.read a (exactValue ρ (p.axis a).1)).any f = true) ↔ At p a f := by
  rw [read_head]
  cases read : (p.options a).head? with
  | none => simp [At,read]
  | some x =>
    have inAxis := face_in ρ (p := p) (a := a) (by
      intro no
      simp [no] at read)
    simp [At,read,inAxis]

theorem at_role (ρ : Value) (key : String) (p : Scope) (b : Panel) (a : String) (f : String → Bool) :
    Allows (exactValue ρ) ((p.atRole b a f).require key) ↔
      At p a (fun x => f (p.current b a x)) := by
  rw [test_allows]
  exact at_read _ _ _ _

theorem batch (p : Scope) (e : Section) (r : Read) (t : Item) :
    Check σ (deathRows p e [t] r) (BatchOK p r t) := by
  simp only [deathRows,List.any_cons,List.any_nil,Bool.or_false,BatchOK]
  refine .append (.cases (fun _ => .of_iff ?_) (fun _ => .nil)) (.of_iff ?_)
  · intro ρ
    simp only [holds_map,pair_allows,day_zero,read_only,Option.any,true_and]
    exact forall_congr' (fun a => forall_congr' (fun _ => at_read _ _ _ _))
  · intro ρ
    simp only [holds_map,at_role,List.forall_mem_filter,Bool.or_eq_true,List.contains_iff_mem,
      decide_eq_true_eq,Affected,and_imp]

theorem fools (p : Scope) (e : Section) (t : Item) :
    Check σ (foolRows p e [t]) (FoolOK p e t) := by
  unfold foolRows FoolOK
  refine .cases (fun _ => .nil) (fun _ => .of_iff ?_)
  intro ρ
  simp only [holds_flatMap,holds_map,pair_allows,day_zero,read_only,Option.any,Bool.and_eq_true,
    List.contains_iff_mem,beq_iff_eq,true_and,cleared]
  refine forall_congr' (fun r => forall_congr' (fun _ =>
    forall_congr' (fun a => forall_congr' (fun _ => ?_))))
  rw [← at_read ρ]
  exact ⟨fun ⟨valid,⟨⟨x,y⟩,z⟩,h⟩ => ⟨x,y,z,valid,h⟩,
    fun ⟨x,y,z,valid,h⟩ => ⟨valid,⟨⟨x,y⟩,z⟩,h⟩⟩

theorem fake (c : Context) (p : Scope) (e : Section) (t : Item)
    (date : items p e.date e.code = [t]) :
    Check σ (fakeRows c p e) (FakeOK c p e t) := by
  simp only [fakeRows,date,FakeOK]
  refine .cases (fun _ => .nil) (fun _ => .of_iff ?_)
  intro ρ
  simp only [holds_one,allows_unary,day_zero,read_only,Option.any,true_and,Bool.or_eq_true,bne_iff_ne]

theorem event (seen : Indexed c) (mem : e ∈ c.events)
    (date : items p e.date e.code = [t]) (named : Named p t)
    (live : ∀ r, InBatch e r → Present p r.post.dead) :
    Check (source c p) (eventRows p e ++ fakeRows c p e) (EventOK c p e t) := by
  have axes := deaths_faces live
  simp only [eventRows,EventOK,date]
  refine .append (.append (.append (.append (actor_check p e t named) ?_) ?_)
    (fools p e t)) (fake c p e t date)
  · have all := Check.all (ρ := source c p)
      (xs := e.body.filter fun r => r.hasDeath || r.spent)
      (f := deathRows p e [t]) (R := fun r => BatchOK p r t) (fun r _ => batch p e r t)
    simpa only [List.mem_filter,InBatch] using all
  · unfold FailureOK
    exact .cases (fun _ => checks_some axes (deaths_iff seen mem live))
      (fun _ => .cases (fun _ => checks_none axes) (fun _ => .nil))

theorem at_event (cast : Real.Cast s g d) (seen : Indexed c) (mem : e ∈ c.events)
    (date : d.ordered.lookup e.date = some (e.code,note,key,actor))
    (live : ∀ r, InBatch e r → Present (exactScope s g d) r.post.dead) :
    let p := exactScope s g d
    Check (source c p) (eventRows p e ++ fakeRows c p e) (EventOK c p e ⟨key,actor⟩) :=
  event seen mem (day_row cast date).1 (day_row cast date).2 live

theorem friends (p : Scope) (e : Section) :
    Check σ (deadFriendRows p e) (FriendsOK p e) := by
  unfold deadFriendRows FriendsOK
  exact .cases (fun _ => .nil) (fun _ => .of_iff (fun ρ => by simp only [holds_map,at_role]))

theorem finish (seen : Indexed c) (mem : e ∈ c.ends)
    (live : Present p (p.names ++ e.start.post.living ++ e.start.post.dead)) :
    Check (source c p) (endRows c p e) (EndOK c p e) := by
  simp only [endRows,EndOK]
  refine .append (friends p e) (.cases (fun _ => .nil) (fun _ => ?_))
  cases current : actualY c p e.start.post with
  | none => exact .nil
  | some y => exact .cases (fun _ => .nil) (fun _ =>
      checks_settle (losses_faces _ live y) (losses_iff seen mem current live))

end Joint.ModuleSupport.Origins
