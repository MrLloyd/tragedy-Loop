import Protagonist.EntryCoverage
import Protagonist.FourthAncestry
import Protagonist.CastFSAll
import Protagonist.ModuleDeltaWrite

/-! 真实请求、延期和恢复所使用的每一页的来源。当前授权独立于来源的旧目标，
    旧目标只定地址，不作为新版本的排除依据。 -/
namespace Joint.EntrySources
open Lean Rule Machine ScheduleProtocol Session ModuleSupport.Delta

def Built (p : Plan) := (∃ q, makePlan q = .ok p) ∨ p.plans = []

structure Issued (s : Session) : Prop where
  authorized : Nonempty s.plan.Grant
  made : Built s.plan
  held : ∀ p ∈ s.recovery, Built p.origin.plan ∧ s.plan.q.extendsOld p.origin.plan.q = true
  pending : ∀ d ∈ s.table.deferred, Built d.page.origin.plan ∧ s.plan.q.extendsOld d.page.origin.plan.q = true

variable {s t u : Session}

theorem Issued.first (h : Issued s) :
    ∃ v vs, s.plan.q.target = v :: vs ∧ v.seat ∈ who := by
  obtain ⟨allow,eq⟩ := h.authorized
  have granted : ∃ a ∈ who, ∃ tail, s.plan.q.target.map Joint.View.seat = a :: tail := by
    unfold seatsFor at eq
    simp only at eq
    split at eq
    · exact ⟨"0",by decide,["1","2"],(Except.ok.inj eq).symm⟩
    split at eq
    · rename_i single
      exact ⟨_,List.mem_cons_of_mem _ (List.contains_iff_mem.mp single),[],(Except.ok.inj eq).symm⟩
    · cases eq
  obtain ⟨a,mem,tail,eq⟩ := granted
  cases cols : s.plan.q.target with
  | nil => simp [cols] at eq
  | cons v vs =>
    rw [cols,List.map_cons] at eq
    exact ⟨v,vs,rfl,(List.cons.inj eq).1.symm ▸ mem⟩

theorem fresh (f : Fresh s) : Issued s :=
  ⟨f.authorized,f.source,by simp [f.rest],by simp [f.deferred]⟩

theorem Issued.resume (h : Issued s) (n : Issued t) (ok : s.resume t = .ok u) :
    Issued u := by
  unfold Session.resume at ok
  split at ok
  · rename_i ext
    cases ok
    refine ⟨n.authorized,n.made,?_,by simp [inheritFrom]⟩
    intro p mem
    rcases List.mem_append.mp ((s.recover_perm t).subset mem) with old|new
    · rcases List.mem_append.mp old with prior|next
      · obtain ⟨d,m,rfl⟩ := List.mem_map.mp prior
        obtain ⟨made,pre⟩ := h.pending d (List.mem_reverse.mp m)
        exact ⟨made,Fourth.extends_trans pre ext⟩
      · obtain ⟨made,pre⟩ := h.held p next
        exact ⟨made,Fourth.extends_trans pre ext⟩
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp new
    exact ⟨n.made,Fourth.extends_self _⟩
  · cases ok

theorem Issued.accept (h : Issued s) (xs : List Hit) (tab : s.plan.Table s.version)
    (pending : ∀ d ∈ tab.deferred, Built d.page.origin.plan ∧ s.plan.q.extendsOld d.page.origin.plan.q = true) :
    Issued (s.accept xs tab) := by
  refine ⟨h.authorized,h.made,?_,pending⟩
  intro p m
  apply h.held p
  simp only [Session.accept] at m
  split at m
  · exact List.mem_of_mem_drop m
  · exact m

theorem Issued.visit (h : Issued s) {k} (ok : s.visit k = .ok t) : Issued t := by
  unfold Session.visit at ok
  rcases rootChoice_spec s k with ⟨_,e,_⟩ | e
  · rw [e] at ok
    cases ok
    exact h.accept _ _ h.pending
  simp only [e] at ok
  split at ok
  · cases ok; exact h.accept _ _ h.pending
  · cases ok; exact h.accept _ _ h.pending
  · contradiction
  · split at ok
    · contradiction
    · cases ok; exact h.accept _ _ h.pending

theorem defer_page {page : Recheck} {q pos d} (ok : pickSlot q page pos = .defer d) :
    d.page = page := by
  unfold pickSlot at ok
  dsimp only at ok
  split at ok
  · contradiction
  split at ok <;> unfold candidate at ok <;> split at ok <;> cases ok <;> rfl

theorem Issued.one (h : Issued s) (ok : s.one = .ok t) : Issued t := by
  unfold Session.one at ok
  cases choose : s.pick <;> rw [choose] at ok
  · exact h.visit ok
  · cases ok; exact h.accept _ _ h.pending
  · rename_i item
    cases ok
    apply h.accept
    intro d mem
    rcases List.mem_cons.mp mem with rfl|prev
    · unfold pick at choose
      split at choose
      · contradiction
      split at choose
      · rename_i page rest eq
        rw [defer_page choose]
        exact h.held page (by rw [eq];simp)
      · rw [defer_page choose]
        exact ⟨h.made,Fourth.extends_self _⟩
    · exact h.pending d prev

theorem Issued.advance (h : Issued s) {n} (ok : s.advance n = .ok t) : Issued t := by
  induction n generalizing s with
  | zero => cases ok; exact h
  | succ n ih =>
    rw [Session.advance] at ok
    cases e : s.one with
    | error => rw [e] at ok; cases ok
    | ok u =>
      rw [e] at ok
      exact ih (h.one e) ok

theorem Issued.run (h : Issued s) {n r} (ok : s.run n = .ok (t,r)) : Issued t := by
  cases reason : s.reason with
  | some why =>
    simp only [Session.run,reason,pure,Except.pure,Except.ok.injEq,Prod.mk.injEq] at ok
    exact ok.1 ▸ h
  | none =>
    cases step : s.advance n with
    | error _ => simp [Session.run,reason,step,Bind.bind,Except.bind,pure,Except.pure] at ok
    | ok v =>
      simp only [Session.run,reason,step,Bind.bind,Except.bind,pure,Except.pure,
        Except.ok.injEq,Prod.mk.injEq] at ok
      exact ok.1 ▸ h.advance step

def Safe (m : Memory) := ∀ s, m = some s → Issued s

theorem preserved {m j u} (pre : Safe m) (e : Change m j u) : Safe u := by
  cases e with
  | kept => exact pre
  | recorded s q old =>
    rintro t eq
    cases eq
    have h := pre s old
    exact ⟨h.authorized,h.made,h.held,h.pending⟩
  | more s t _ _ old _ _ run =>
    rintro x eq
    cases eq
    exact (pre s old).run run
  | opened _ _ _ _ f _ _ _ run =>
    rintro x eq
    cases eq
    exact (fresh f).run run
  | append s _ _ _ _ _ old f _ _ _ res run =>
    rintro x eq
    cases eq
    exact ((pre s old).resume (fresh f) res).run run

theorem requests {m : Memory} (pre : Safe m) (lines : List String) :
    Safe (EntryCoverage.feed m lines) := by
  induction lines generalizing m with
  | nil => exact pre
  | cons line tail ih =>
    apply ih
    cases e : Json.parse line with
    | ok j => exact preserved pre (request_change m e)
    | error => simpa [request,e,Bind.bind,Except.bind,reject] using pre

theorem actual {lines} (ok : EntryCoverage.feed none lines = some s) : Issued s :=
  requests (m := none) (by intro t h; contradiction) lines s ok

end Joint.EntrySources
