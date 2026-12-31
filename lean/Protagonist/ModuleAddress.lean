import Protagonist.ModuleSourceProof
import Protagonist.CastAddress

/-! 由任意原始重放还原读点与各席字母，刻画每个制作地址实际要求的四种观察。
    在第一条相关消息以前，所有地址直接给出 ObservationSupport。 -/
namespace Joint.ModuleSupport
open Rule Machine CastStage SlotRelation

variable {q : Query} {root t : State} {j : Lean.Json} {ls : List Label}
  {v : Joint.View} {vs : Target}

theorem start_log (init : Start q j root) : root.log = [] := by
  have h := restore_path init (show replay Round.program root [] = .ok root from rfl)
  simpa using h

theorem seat_iff (a k : String) (xs : List Msg) :
    (a,k) ∈ bySeat a xs ↔ ("字母",[k]) ∈ xs := by
  simp only [bySeat,List.mem_filterMap]
  constructor
  · rintro ⟨⟨b,ys⟩,mem,h⟩
    split at h
    · cases h
      simp_all
    · contradiction
  · exact fun mem => ⟨("字母",[k]),mem,rfl⟩

theorem seat_valid {a b k : String} {xs : List Msg} (mem : (a,k) ∈ bySeat b xs) : a = b := by
  obtain ⟨⟨u,ys⟩,_,h⟩ := List.mem_filterMap.mp mem
  split at h
  · cases h
    rfl
  · contradiction

theorem replay_letters (cols : q.target = v :: vs)
    (init : Start q j root) (run : replay Round.program root ls = .ok t)
    (hit : exactView q.target t = true) (a k : String) :
    (a,k) ∈ (prepare q).letters ↔
      (∃ u ∈ q.target, u.seat = a) ∧
      ∃ r, ActualRead root t a r ∧ r.msg = ("字母",[k]) := by
  rw [prepare_of_exact cols hit]
  simp only [observed,List.mem_flatMap,← active_reads (start_log init) (replay_reach run)]
  constructor
  · rintro ⟨u,mem,h⟩
    have eq := seat_valid h
    subst a
    obtain ⟨pre,post,eq⟩ := List.append_of_mem ((seat_iff _ _ _).mp h)
    refine ⟨⟨u,mem,rfl⟩,_,(records_iff _ _ _ _).mpr ⟨pre,_,post,eq,rfl⟩,rfl⟩
  · rintro ⟨⟨u,mem,rfl⟩,r,found,eq⟩
    refine ⟨u,mem,(seat_iff _ _ _).mpr ?_⟩
    obtain ⟨pre,m,post,h,rfl⟩ := (records_iff _ _ _ _).mp found
    change m = _ at eq
    simp [h,eq]

def Trigger (r : Read) : Prop :=
  relevant r = true ∨ r.kind = "事件" ∨
    (r.changed = true ∧ r.post.phase = "轮末") ∨
    (r.changed = true ∧ r.post.phase = "轮初")

theorem sections_empty (test : Read → Bool) (xs : List Read) :
    (sections test xs).isEmpty = true ↔ ∀ r ∈ xs, test r = false := by
  induction xs with
  | nil => simp [sections]
  | cons r xs ih =>
    cases h : test r <;> simp [sections,h,ih]

theorem extracted_empty (h : Header) (xs : List Msg) :
    (extract h xs).empty = true ↔ ∀ r ∈ records {} 0 xs, ¬ Trigger r := by
  simp only [Context.empty,extract,Bool.and_eq_true,sections_empty]
  simp [Trigger,forall_and,or_assoc,and_assoc,and_left_comm,and_comm]
  intro _ _
  constructor
  · rintro ⟨a,b⟩
    exact ⟨fun r hr h => Bool.eq_false_iff.mpr (fun yes => a r hr yes h),
           fun r hr h => Bool.eq_false_iff.mpr (fun yes => b r hr yes h)⟩
  · rintro ⟨a,b⟩
    exact ⟨fun r hr yes h => Bool.eq_false_iff.mp (a r hr h) yes,
           fun r hr yes h => Bool.eq_false_iff.mp (b r hr h) yes⟩

theorem before_read (cols : q.target = v :: vs)
    (init : Start q j root) (run : replay Round.program root ls = .ok t)
    (hit : exactView q.target t = true) (m : q.header.m ≠ "FS") :
    (prepare q).empty = true ↔ ∀ r, ActualRead root t v.seat r → ¬ Trigger r := by
  rw [prepare_of_exact cols hit]
  simp only [observed,beq_iff_eq,m,↓reduceIte,← active_reads (start_log init) (replay_reach run)]
  exact extracted_empty q.header _

/-- 对应 ObservationSupport 的四档参数。最后一档量化所有子列所含的赋值，
    覆盖真实路径上的前缀。具体角色读取用语义槽，书写仍取原地址。 -/
inductive Asked (g : Input) (d : Digits) : Assigned → Option Make.Calendar → Option Lean.Json → Prop
  | blank : Asked g d [] none none
  | outside : Asked g d d.alt none none
  | dated : Asked g d d.alt (some d.ordered) none
  | more (u) (sub : u ⊆ d.alt ++ named g.sorted d.sem) :
      Asked g d u (some d.ordered) (some d.ex)

theorem calls_iff (cols : q.target = v :: vs) (hit : exactView q.target t = true)
    (m : q.header.m ≠ "FS") (g : Input) (d : Digits) :
    ObservationSupport g d (Session.observations q) ↔
      ∀ u ds ex, Asked g d u ds ex → Supported (observed t q v) g.p g.names u ds ex := by
  constructor
  · intro ok u ds ex call
    apply (observation_iff cols hit m _ _ _ _ _).mp
    cases call with
    | blank => exact ok.blank
    | outside => exact ok.alt
    | dated => exact ok.dates
    | more u sub => exact ok.more u sub
  · intro all
    have one : ∀ u ds ex, Asked g d u ds ex →
        Session.observations q g.p g.names u ds ex = true :=
      fun _ _ _ h => (observation_iff cols hit m _ _ _ _ _).mpr (all _ _ _ h)
    exact ⟨one _ _ _ .blank,one _ _ _ .outside,one _ _ _ .dated,
      fun u sub => one _ _ _ (.more u sub)⟩

theorem before_read_kept (cols : q.target = v :: vs)
    (init : Start q j root) (run : replay Round.program root ls = .ok t)
    (hit : exactView q.target t = true) (m : q.header.m ≠ "FS")
    (quiet : ∀ r, ActualRead root t v.seat r → ¬ Trigger r) (g : Input) (d : Digits) :
    ObservationSupport g d (Session.observations q) := by
  have empty := (before_read cols init run hit m).mpr quiet
  rw [prepare_of_exact cols hit] at empty
  exact (calls_iff cols hit m g d).mpr (fun _ _ _ _ => Or.inl empty)

theorem start_kept (cols : q.target = v :: vs)
    (init : Start q j root) (hit : exactView q.target root = true) (m : q.header.m ≠ "FS")
    (g : Input) (d : Digits) :
    ObservationSupport g d (Session.observations q) := by
  apply before_read_kept cols init (ls := []) rfl hit m _ g d
  simp [← active_reads (start_log init) (.initial : Reach Round.program root root),
    visible,start_log init,records]

/-- 所有读点都可以切回本次原始标签列。保留同批位置，切分不要求一条边只发一次。 -/
theorem split_read (init : Start q j root) (run : replay Round.program root ls = .ok t)
    (hit : exactView q.target t = true) {a : String} {r : Read}
    (used : ActualRead root t a r) :
    ∃ pre s n l ms u post, ls = pre ++ l :: post ∧
      replay Round.program root pre = .ok s ∧ normalize Round.program s = .ok (some n) ∧
      l ∈ n.labels ∧ execute Round.program s n l = .ok u ∧
      EffectSupport.published s n l.values = .ok ms ∧ r ∈ slice s a ms ∧
      replay Round.program u post = .ok t ∧ EffectSupport.keep q.target s n l.values = true := by
  obtain ⟨s,u,n,l,ms,leading,norm,legal,ran,out,mem,tail⟩ := used
  obtain ⟨pre,hr⟩ := reach_replay leading
  obtain ⟨post,hp⟩ := reach_replay tail
  have h : step Round.program s l = .ok u := edge_iff.mpr ⟨n,norm,legal,ran⟩
  have full : replay Round.program root (pre ++ l :: post) = .ok t := by
    simp [replay_add,hr,replay,h,Except.bind,hp]
  exact ⟨pre,s,n,l,ms,u,post,(restore_path init run).symm.trans (restore_path init full),
    hr,norm,legal,ran,out,mem,hp,(EffectSupport.exact_effect ran).mpr (fits_of_replay hp hit)⟩

theorem address_iff (cols : q.target = v :: vs)
    (init : Start q j root) (run : replay Round.program root ls = .ok t)
    (hit : exactView q.target t = true) (m : q.header.m ≠ "FS") (g : Input) (d : Digits) :
    ObservationSupport g d (Session.observations q) ↔
    (∀ r, ActualRead root t v.seat r → ¬ Trigger r) ∨
      ∀ u ds ex, Asked g d u ds ex →
        ∃ p ∈ scopes q.header.m [g.p] g.names u ds ex, ∃ ρ, Requirements (observed t q v) p ρ := by
  rw [calls_iff cols hit m,← before_read cols init run hit m,prepare_of_exact cols hit]
  by_cases quiet : (observed t q v).empty = true
  · simp [Supported,quiet]
  · simp only [Supported,quiet,Bool.false_eq_true,false_or]
    rfl

theorem reject_origin (cols : q.target = v :: vs)
    (init : Start q j root) (run : replay Round.program root ls = .ok t)
    (hit : exactView q.target t = true) (m : q.header.m ≠ "FS")
    {g : Input} {d : Digits} (fail : ¬ ObservationSupport g d (Session.observations q)) :
    (∃ r, ActualRead root t v.seat r ∧ Trigger r) ∧
      ∃ u ds ex, Asked g d u ds ex ∧
        ∀ p ∈ scopes q.header.m [g.p] g.names u ds ex, ∀ ρ, ¬ Requirements (observed t q v) p ρ := by
  simpa [address_iff cols init run hit m,not_or,Classical.not_forall] using fail

theorem keep_at_address (cols : q.target = v :: vs)
    (init : Start q j root) (run : replay Round.program root ls = .ok t)
    (hit : exactView q.target t = true) (m : q.header.m ≠ "FS")
    {s : Seed} {g : Input} {d : Digits} {cap i : Nat} {row : Row}
    (dec : Decoded s g cap i d)
    (head : FirstSupport.keep q (dated s g d.ordered) = true)
    (localOk : CastSupport s g d row)
    (atRead : ∀ r, ActualRead root t v.seat r → Trigger r →
      ∀ u ds ex, Asked g d u ds ex →
        ∃ p ∈ scopes q.header.m [g.p] g.names u ds ex, ∃ ρ, Requirements (observed t q v) p ρ) :
    CastStage.keep s cap (Session.observations q) (FirstSupport.keep q) g i = true := by
  refine keep_decoded dec ((address_iff cols init run hit m g d).mpr ?_) head localOk
  by_cases any : ∃ r, ActualRead root t v.seat r ∧ Trigger r
  · obtain ⟨r,mem,yes⟩ := any
    exact Or.inr (atRead r mem yes)
  · exact Or.inl (fun r hr trig => any ⟨r,hr,trig⟩)

end Joint.ModuleSupport
