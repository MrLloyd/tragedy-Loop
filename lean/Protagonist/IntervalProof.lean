import Protagonist.Interval
namespace Joint.Interval
open Rule Machine Control Rule.Space

def CanFinish (h : Target) (t : State) : Prop :=
  ∃ ls u, replay Round.program t ls = .ok u ∧ exactView h u = true

theorem fits_tail {h t} (ok : CanFinish h t) : fits h t = true := by
  obtain ⟨_,_,r,e⟩ := ok
  exact fits_of_replay r e

theorem projected (h : Target) (s : State) (l ms r pc) :
    push h (projectAt h s) ms r pc = projectAt h (record s l ms r pc) := by
  simp only [projectAt,push,EffectSupport.receipt_groups]
  congr 1
  · simp [snapshot,record]
  · funext i
    exact (visible_record _ _ _ _ _ _).symm

theorem changes_eq (h s n env) :
    changes (projectAt h s) (input n) env = executePatch Round.program s n env := rfl

theorem link_of_execute {s n l t} (h)
    (e : execute Round.program s n l = .ok t) :
    link h (projectAt h s) (input n) l.values = .ok (projectAt h t) := by
  unfold execute at e
  simp only [SlotBridge.bindOK] at e
  obtain ⟨env,a,⟨raw,u⟩,b,cs,branches,⟨g,out⟩,single,pc,exit,v,c,ms,d,r⟩ := e
  cases r
  simp only [link,SlotBridge.bindOK]
  exact ⟨env,a,(raw,u),(changes_eq ..).trans b,cs,branches,(g,out),single,pc,exit,v,c,
    ms,d,congrArg Except.ok (projected ..)⟩

theorem demand_of_resolve {s f tail n} (h)
    (e : resolve Round.program s f tail = .ok n) :
    demand (projectAt h s) f tail = .ok (input n,n.dom) := by
  unfold resolve at e
  simp only [SlotBridge.bindOK] at e
  obtain ⟨xs,act,a,one,_,_,g,_,⟨m,d,b⟩,offer,rest⟩ := e
  split at rest
  · contradiction
  · split at rest
    · contradiction
    · cases rest
      simp only [demand,SlotBridge.bindOK]
      exact ⟨xs,act,a,one,(m,d,b),offer,rfl⟩

theorem forced_value {d vs w} (m : vs ∈ Domain.enumerate d) (e : forced d = some w) :
    vs = w := by
  simp only [forced,Domain.nth_eq] at e
  cases hx : d.enumerate with
  | nil => simp [hx] at m
  | cons a xs =>
    cases xs with
    | nil =>
      simp [hx] at m e
      exact m.trans e
    | cons b bs => simp [hx] at e

theorem scan_at {d test vs j} (pos : Domain.nth? d j = some vs)
    (pass : test vs = true) {i k : Nat} (lo : i ≤ j) (hi : j < i + k) :
    scan d test i k = true := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    rw [scan]
    by_cases eq : i = j
    · subst i
      simp [pos,pass]
    · split
      · rfl
      · split
        · rfl
        · exact ih (by omega) (by omega)

theorem scan_mem {d test vs} (mem : vs ∈ Domain.enumerate d) (pass : test vs = true) :
    scan d test 0 d.card = true := by
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp mem
  have inRange := (List.getElem?_eq_some_iff.mp hj).choose
  exact scan_at (by rw [Domain.nth_eq]; exact hj : d.nth? j = some vs) pass (Nat.zero_le _)
    (by rwa [Domain.card_eq,Nat.zero_add])

theorem consistent_of_execute {h s n l t}
    (ex : execute Round.program s n l = .ok t) (fit : fits h t = true) :
    consistent h (projectAt h s) (input n) (remainder h (projectAt h s)) l.values = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨Action.keep_execute ex fit,?_⟩
  obtain ⟨ms,m,r,pc,rfl⟩ := EffectSupport.delta ex
  have me : observed (projectAt h s) (input n) l.values = .ok ms := m
  unfold matchesPost
  rw [me]
  have ok : compatible h (projectAt h (record s l ms r pc)) = true := fit
  rw [← projected] at ok
  exact ok

theorem ordered_mem {h p a d test vs} (mem : vs ∈ Domain.enumerate d) (pass : test vs = true) :
    ordered h p a d test = true :=
  Bool.or_eq_true_iff.mpr (.inr (scan_mem mem pass))

theorem extend_of_execute {h s n l t} {next : Cut → Bool}
    (ex : execute Round.program s n l = .ok t) (tail : next (projectAt h t) = true) :
    extend h (projectAt h s) (input n) next l.values = true := by
  simp only [extend,link_of_execute h ex,tail]

theorem anyChoice_of_execute {h s n l t} {next : Cut → Bool}
    (mem : l.values ∈ n.dom.enumerate)
    (ex : execute Round.program s n l = .ok t) (fit : fits h t = true)
    (tail : next (projectAt h t) = true) :
    anyChoice h (projectAt h s) (input n) n.dom next = true :=
  ordered_mem mem (Bool.and_eq_true_iff.mpr
    ⟨Action.keep_execute ex fit,extend_of_execute ex tail⟩)

theorem zero_necessary {h s} (ok : CanFinish h s) :
    back h 0 (projectAt h s) = true := by
  have fit : compatible h (projectAt h s) = true := fits_tail ok
  rw [back,fit,Bool.true_and]
  obtain ⟨ls,u,run,hit⟩ := ok
  cases ls with
  | nil => cases run; exact Bool.or_eq_true_iff.mpr (.inl hit)
  | cons l ls =>
    cases e : step Round.program s l with
    | error => simp [replay,e,Except.bind] at run
    | ok t =>
      obtain ⟨n,ne,_⟩ := edge_iff.mp e
      cases pc : s.pc <;> simp [ended,projectAt,pc]
      simp [normalize,pc] at ne

theorem back_necessary (k : Nat) {h s} (ok : CanFinish h s) :
    back h k (projectAt h s) = true := by
  induction k generalizing s with
  | zero => exact zero_necessary ok
  | succ k ih =>
    have fit : compatible h (projectAt h s) = true := fits_tail ok
    rw [back,fit]
    simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte]
    obtain ⟨ls,u,run,hit⟩ := ok
    cases ls with
    | nil =>
      cases run
      exact if_pos (show stop h (projectAt h s) = true from hit)
    | cons l ls =>
      cases e : step Round.program s l with
      | error => simp [replay,e,Except.bind] at run
      | ok t =>
        simp only [replay,e,Except.bind] at run
        obtain ⟨n,ne,m,ex⟩ := edge_iff.mp e
        obtain ⟨vs,vm,rfl⟩ := List.mem_map.mp m
        split
        · rfl
        · have pos : ∃ f tail, s.pc = .live (.run f) tail ∧
              resolve Round.program s f tail = .ok n := by
            unfold normalize at ne
            split at ne <;> try (simp at ne; done)
            rename_i f tail eq
            refine ⟨f,tail,eq,?_⟩
            cases r : resolve Round.program s f tail <;> simp [r,Except.map] at ne
            exact congrArg Except.ok ne
          obtain ⟨f,tail,pos,r⟩ := pos
          have pc : (projectAt h s).pc = .live (.run f) tail := pos
          simp only [pc,demand_of_resolve h r]
          cases choice : forced n.dom with
          | none => exact anyChoice_of_execute vm ex (fits_of_replay run hit) (ih ⟨ls,u,run,hit⟩)
          | some w =>
            have eq := forced_value vm choice
            subst w
            exact extend_of_execute ex (ih ⟨ls,u,run,hit⟩)

theorem supported {h s n l t} (e : execute Round.program s n l = .ok t)
    (ok : CanFinish h t) : keep h s n l.values = true := by
  simp only [keep,link_of_execute h e]
  exact back_necessary _ ok

end Joint.Interval
