import Protagonist.ModuleOpening

/-! 原地址到各局部因子的充分条件，及已见轮初尚无授牌时的直接实例。 -/
namespace Joint.ModuleSupport
open Rule Machine CastStage SlotRelation

variable {s : Seed} {g : Input} {d : Digits} {cap i : Nat}
  {q : Query} {v : Joint.View} {vs : Target} {t : State}

theorem keep_from_address (cols : q.target = v :: vs) (hit : exactView q.target t = true)
    (m : q.header.m ≠ "FS") (aligned : s.m = q.header.m)
    (dec : Decoded s g cap i d)
    (rows : ∀ u ds ex, Asked g d u ds ex →
      ∃ ρ, Requirements (observed t q v) (fromAddress s g d u ds ex) ρ) :
    ObservationSupport g d (Session.observations q) := by
  apply (calls_iff cols hit m _ _).mpr
  intro u ds ex h
  have mem := actual_scope dec h
  rw [aligned] at mem
  exact Or.inr ⟨_,mem,rows _ _ _ h⟩

def Early (c : Context) : Prop :=
  c.notifications = [] ∧ c.events = [] ∧ c.ends = [] ∧
    ∀ e ∈ c.starts, e.exit = none ∧ e.body = [] ∧ e.start.post.attached = []

theorem grant_before (c : Context) (p : Scope) (z : Section)
    (exit : z.exit = none) (body : z.body = []) (clear : z.start.post.attached = []) :
    startRows c p z = [] := by
  simp [startRows,grantRows,exit,body,clear]

theorem early_iff (c : Context) (p : Scope) (h : Early c) (ρ : Value) :
    Requirements c p ρ ↔ Holds ρ p.cover := by
  obtain ⟨a,b,f,all⟩ := h
  have rows : ∀ z ∈ c.starts, Holds ρ (startRows c p z) := by
    intro z hz
    obtain ⟨exit,body,clear⟩ := all _ hz
    simp [grant_before c p z exit body clear,Holds]
  simp [Requirements,a,b,f]
  exact fun _ => rows

theorem no_cover (dec : Decoded s g cap i d)
    (skip : s.m ≠ "BTX+" ∨ g.cards.length ≤ g.p.slots.length)
    (u ds ex) : (fromAddress s g d u ds ex).cover = [] := by
  have absent : optionText (some d.ex) "t" = none := by
    have t := (decoded_extras dec).2
    rcases skip with ne|le
    · simpa [Covers,ne] using t
    · simpa [Covers,Nat.not_lt.mpr le] using t
  simp [Scope.cover,fromAddress,absent]

/-- 当实际重放刚揭出轮初，段内还没有后续行和附着时，不假设任何表支持。
    若存在十周年覆面，另需原槽为普通平民，此处限定无覆面的分支。 -/
theorem first_opening (cols : q.target = v :: vs) (hit : exactView q.target t = true)
    (m : q.header.m ≠ "FS") (aligned : s.m = q.header.m)
    (dec : Decoded s g cap i d)
    (skip : s.m ≠ "BTX+" ∨ g.cards.length ≤ g.p.slots.length)
    (early : Early (observed t q v)) :
    ObservationSupport g d (Session.observations q) := by
  apply keep_from_address cols hit m aligned dec
  intro u ds ex _
  refine ⟨fun _ => "0",(early_iff _ _ early _).mpr ?_⟩
  simp [no_cover dec skip,Holds]

end Joint.ModuleSupport
