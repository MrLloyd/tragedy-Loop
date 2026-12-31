import Protagonist.ModuleEventBound

/-! 从真实通过者到传播上界，从传播下界到真实通过者。大人物的
    领地未公开时，上界不约束选区，下界不作额外断定。 -/
namespace Joint.ModuleSupport.Origin
open Rule Rule.Agree Rule.Space.Cost Rule.Space.Safety Rule.Machine
  Rule.Deal Rule.Deal.Evidence Rule.Event.Evidence SlotRelation CastStage Real Delta
open Rule.Casting hiding card
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {q : Query} {r : Seed} {g : Input} {d : Digits} {cap i : Nat}
    {root s u t : State} {n : Normal} {l : Label} {ms : List Message}
    {env : Row} {mid post : Snapshot} {raw wire : V} {old : List Message}
    {a : String} {e : Section} {note key actor : String}

variable {snap : Snapshot} {p : Panel} {w : Row} {x : String} {z : V} {item : Item}


def InRange (p : Panel) (area : String) : Prop :=
  ∀ z, p.territory = some z → area = p.zone "大人物" ∨ area = z

variable {area : String}

theorem sweep_range (loc : InRange p area) (x y : String) :
    let seen := ((if y == "大人物" then area else p.zone y) == p.zone x)
    (sweep p x true y = true → seen = true) ∧ (seen = true → sweep p x false y = true) := by
  by_cases chief : y = "大人物"
  · subst y
    simp [sweep]
    constructor
    · intro here given
      exact (loc _ given).elim (fun h => h.trans here) id
    · intro eq
      cases got : p.territory with
      | none => simp
      | some z =>
        rcases loc _ got with same|same
        · exact .inl (.inl (same.symm.trans eq))
        · exact .inr (congrArg some (same.symm.trans eq))
  · simp [sweep,chief]

theorem force_range (loc : InRange p area) (r : Seed) (g : Input) (d : Digits) (x : String) (item : Item) :
    (certainForce r g d p item x true = true → forced r g d p item x area = true) ∧
    (forced r g d p item x area = true → certainForce r g d p item x false = true) := by
  simp only [certainForce,forced,broad,detects,surveillance,Bool.or_eq_true,List.any_eq_true,
    Bool.and_eq_true]
  constructor
  · rintro ((easy|⟨hm,y,mem,yes,here⟩)|watch)
    · exact .inl (.inl easy)
    · exact .inl (.inr ⟨hm,y,mem,yes,(sweep_range loc x y).1 here⟩)
    · exact .inr watch
  · rintro ((easy|⟨hm,y,mem,yes,here⟩)|watch)
    · exact .inl (.inl easy)
    · exact .inl (.inr ⟨hm,y,mem,yes,(sweep_range loc x y).2 here⟩)
    · exact .inr watch

theorem TrialView.limit_range (h : TrialView r g d p snap item)
    (member : x ∈ item.names) (area : String) :
    (thresholdBound r g d p item x true = true → earns snap x area) ∧
    (earns snap x area → thresholdBound r g d p item x false = true) := by
  unfold thresholdBound earns
  cases atLimit : listedLimit (exactScope r g d) x with
  | none => simp
  | some n => simp [h.reaches member _ atLimit]

theorem Announcement.interval (h : Announcement d root t a e s u n l ms env mid raw old post wire)
    (dec : Decoded r g cap i d) (init : Start q (d.json r g) root)
    (loaded : ∃ p, Make.loadSlots r.m p = .ok g.p)
    (view : TrialView r g d e.start.prior (Source.view (snapshot s)) item)
    (member : x ∈ item.names) (loc : InRange e.start.prior area) :
    let pass := (exactScope r g d).pass e.start.prior item x (nowRole r g d e.start.prior x)
    let hit := eligible (Source.view (snapshot s)) x (.key "区域" area)
    (pass true = true → hit) ∧ (hit → pass false = true) := by
  obtain ⟨ban,only,equiv⟩ := h.criteria dec init loaded view member area
  have auto := force_range loc r g d x item
  have total := view.limit_range member area
  dsimp only
  rw [normalized (cast dec init) view.names,normalized (cast dec init) view.names,equiv]
  constructor
  · rintro ⟨alive,no,free,pass⟩
    exact ⟨alive,Bool.eq_false_iff.mpr (fun y => no rfl (only y)),free,
      Or.imp auto.1 total.1 pass⟩
  · rintro ⟨alive,_,free,pass⟩
    exact ⟨alive,by simp,free,Or.imp auto.2 total.2 pass⟩

theorem Announcement.entry_of_range (h : Announcement d root t a e s u n l ms env mid raw old post wire)
    (dec : Decoded r g cap i d) (init : Start q (d.json r g) root)
    (loaded : ∃ p, Make.loadSlots r.m p = .ok g.p)
    (view : TrialView r g d e.start.prior (Source.view (snapshot s)) item)
    (single : item.crowd = false)
    (loc : InRange e.start.prior area)
    (hit : e.announced = true ↔ ∃ x ∈ item.names, eligible (Source.view (snapshot s)) x (.key "区域" area)) :
    entryOK (exactScope r g d) e item = true := by
  rw [entryOK,if_neg (by simp [single]),beq_iff_eq]
  cases report : e.announced with
  | true =>
    obtain ⟨x,m,yes⟩ := hit.mp report
    refine List.any_eq_true.mpr ⟨x,m,?_⟩
    simp only [↓reduceIte,Origins.slot_one (cast dec init) (view.actor _ m),List.any_cons,
      List.any_nil,Bool.or_false]
    exact (h.interval dec init loaded view m loc).2 yes
  | false =>
    apply Bool.eq_false_iff.mpr
    intro excluded
    obtain ⟨x,m,yes⟩ := List.any_eq_true.mp excluded
    simp only [Bool.false_eq_true,↓reduceIte,Origins.slot_one (cast dec init) (view.actor _ m),
      List.all_cons,List.all_nil,Bool.and_true] at yes
    exact Bool.false_ne_true (report.symm.trans (hit.mpr ⟨x,m,(h.interval dec init loaded view m loc).1 yes⟩))

end Joint.ModuleSupport.Origin
