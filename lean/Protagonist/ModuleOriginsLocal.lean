import Protagonist.ModuleOriginsNotice
import Protagonist.ModuleReadNames

/-! 每项只问原始读值和已激活的语义判断。日期存在、名称来源、列编号、
    暂缓与否所用的同一赋值都从原地址和重放取得，不附加到调用者的义务。 -/
namespace Joint.ModuleSupport.Origins
open Rule Machine CastStage SlotRelation

def Dated (c : Context) (p : Scope) (d : Digits) (e : Section) :=
  ∀ note key actor, d.ordered.lookup e.date = some (e.code,note,key,actor) →
    EventOK c p e ⟨key,actor⟩

def Local (c : Context) (p : Scope) (d : Digits) :=
  CoverOK p ∧
  (∀ r ∈ c.notifications, IdentityOK c p d r ∧ PlacementOK c p r ∧ LettersOK c p r) ∧
  (∀ e ∈ c.events, Dated c p d e) ∧
  (∀ e ∈ c.ends, EndOK c p e) ∧
  (∀ e ∈ c.starts, StartOK c p e)

variable {s : Seed} {g : Input} {d : Digits} {cap i : Nat}
    {q : Query} {root t : State} {v : Joint.View} {vs : Target} {ls : List Label}

theorem observed_event (cols : q.target = v :: vs) (init : Start q (d.json s g) root)
    (run : replay Round.program root ls = .ok t) (hit : exactView q.target t = true)
    (dec : Decoded s g cap i d) {e : Section} (mem : e ∈ (observed t q v).events) :
    let c := observed t q v
    let p := exactScope s g d
    Check (source c p) (eventRows p e ++ fakeRows c p e) (Dated c p d e) := by
  have live : ∀ r, InBatch e r → Present (exactScope s g d) r.post.dead := by
    intro r batch
    have h : Reads (observed t q v) r := Or.inr
      ⟨e,List.mem_append_left _ (List.mem_append_left _ mem),Or.inr (.inl batch.1)⟩
    have listed := (Delta.observed_names cols init run hit dec h).2
    exact (present_iff.mp (Delta.ListedPanel.present dec listed).1).2
  have direct := fun {note key actor} (date : d.ordered.lookup e.date = some (e.code,note,key,actor)) =>
    at_event (Real.cast dec init) (indexed t q v) mem date live
  refine ⟨fun σ rows _ _ _ day => (direct day).read σ rows,?_⟩
  obtain ⟨note,key,actor,date⟩ := Delta.observed_dates cols init run hit dec _ mem
  exact fun ok => (direct date).write (ok _ _ _ date)

theorem observed_end (cols : q.target = v :: vs) (init : Start q (d.json s g) root)
    (run : replay Round.program root ls = .ok t) (hit : exactView q.target t = true)
    (dec : Decoded s g cap i d) {e : Section} (mem : e ∈ (observed t q v).ends) :
    let c := observed t q v
    let p := exactScope s g d
    Check (source c p) (endRows c p e) (EndOK c p e) := by
  have h : Reads (observed t q v) e.start := Or.inr
    ⟨e,List.mem_append_left _ (List.mem_append_right _ mem),Or.inl rfl⟩
  have listed := (Delta.observed_names cols init run hit dec h).2
  exact finish (indexed t q v) mem (Delta.ListedPanel.present dec listed).1

theorem observed_start (cols : q.target = v :: vs) (init : Start q (d.json s g) root)
    (run : replay Round.program root ls = .ok t) (hit : exactView q.target t = true)
    (dec : Decoded s g cap i d) {e : Section} (mem : e ∈ (observed t q v).starts) :
    let c := observed t q v
    let p := exactScope s g d
    Check (source c p) (startRows c p e) (StartOK c p e) := by
  have h : Reads (observed t q v) e.start := Or.inr
    ⟨e,List.mem_append_right _ mem,Or.inl rfl⟩
  have listed := (Delta.observed_names cols init run hit dec h).2
  have full := present_iff.mp (present_iff.mp (Delta.ListedPanel.present dec listed).1).1
  exact start (indexed t q v) mem full.2 full.1

theorem observed_letters (dec : Decoded s g cap i d) {r : Read} (mem : r ∈ (observed t q v).notifications) :
    let c := observed t q v
    let p := exactScope s g d
    Check (source c p) (LLrows c p r) (LettersOK c p r) := by
  apply letter (indexed t q v) mem
  intro a member
  apply occupied dec
  change a ∈ qualificationNames g.names at member
  unfold qualificationNames at member
  split at member
  · exact (List.mem_cons.mp member).symm
  · exact Or.inl member

theorem all_rows (cols : q.target = v :: vs) (init : Start q (d.json s g) root)
    (run : replay Round.program root ls = .ok t) (hit : exactView q.target t = true)
    (dec : Decoded s g cap i d) :
    let c := observed t q v
    let p := exactScope s g d
    Check (source c p) (c.factors p) (Local c p d) := by
  let c := observed t q v
  let p := exactScope s g d
  let ρ := source c p
  have dates : ∀ n title note, c.header.calendar.lookup n = some (title,note) → Scheduled d n title :=
    fun _ _ _ h => Calendar.scheduled cols init dec h
  have ids := identity (σ := ρ) (s := s) (g := g) c d
  have notes := fun {x} m => observed_letters (t:=t) (v:=v) (q:=q) dec (r := x) m
  have events := fun {x} m => observed_event cols init run hit dec (e := x) m
  have ends := fun {x} m => observed_end cols init run hit dec (e := x) m
  have starts := fun {x} m => observed_start cols init run hit dec (e := x) m
  constructor
  · intro σ found
    obtain ⟨base,info,seen,late,early⟩ := (requirements_iff _ _ _).mp found
    refine ⟨(cover (σ := ρ) p).read σ base,?_,?_,
      fun e mem => (ends mem).read σ (late e mem),
      fun e mem => (starts mem).read σ (early e mem)⟩
    · intro r mem
      obtain ⟨id,placed,order⟩ := info r mem
      exact ⟨(ids r dates).read σ id,(placement (σ := ρ) c p r).read σ placed,
        (notes mem).read σ order⟩
    · exact fun e mem => (events mem).read σ ((holds_append _ _ _).mpr (seen e mem))
  · rintro ⟨base,info,seen,late,early⟩
    apply (requirements_iff _ _ _).mpr
    refine ⟨(cover p).write base,?_,?_,
      fun e mem => (ends mem).write (late e mem),
      fun e mem => (starts mem).write (early e mem)⟩
    · intro r mem
      obtain ⟨id,placed,order⟩ := info r mem
      exact ⟨(ids r dates).write id,(placement c p r).write placed,(notes mem).write order⟩
    · exact fun e mem => (holds_append _ _ _).mp ((events mem).write (seen e mem))

theorem full_iff (cols : q.target = v :: vs) (init : Start q (d.json s g) root)
    (run : replay Round.program root ls = .ok t) (hit : exactView q.target t = true)
    (dec : Decoded s g cap i d) :
    FullRow (observed t q v) s g d ↔ Local (observed t q v) (exactScope s g d) d := by
  have checked := all_rows cols init run hit dec
  constructor
  · rintro ⟨σ,h⟩
    exact checked.read σ ((requirements_iff _ _ _).mpr h)
  · exact fun h => ⟨_,(requirements_iff _ _ _).mp (checked.write h)⟩

theorem keep_from_local (cols : q.target = v :: vs) (init : Start q (d.json s g) root)
    (run : replay Round.program root ls = .ok t) (hit : exactView q.target t = true)
    (m : q.header.m ≠ "FS") (dec : Decoded s g cap i d)
    (ok : Local (observed t q v) (exactScope s g d) d) :
    ObservationSupport g d (Session.observations q) :=
  Delta.keep_from_row cols init run hit m dec ((full_iff cols init run hit dec).mpr ok)

end Joint.ModuleSupport.Origins
