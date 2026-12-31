import Protagonist.ModuleSchedule

/-! 由实际观察分支取回死时、无失败与轮末的来源。
    同一函数同时承担此处的原槽、共同日期与其他全部读点。 -/
namespace Joint.ModuleSupport
open Rule Machine Support

def SlotAt (p : Scope) (ρ : Value) (a : String) (r : Slot) :=
  p.read a (ρ (p.axis a).1) = some r

theorem role_iff (p : Scope) (ρ : Value) (b : Panel) (a : String) (pred : String → Bool) :
    (p.atRole b a pred).holds (ρ (p.axis a).1) = true ↔
    ∃ r, SlotAt p ρ a r ∧ pred (p.current b a r) = true := by
  unfold SlotAt
  simp only [Scope.atRole,Scope.slot]
  cases p.read a (ρ (p.axis a).1) <;> simp

def Affected (r : Read) (a : String) :=
  a ∈ r.prior.living ∧ (a ∈ r.post.dead ∨ r.post.count a "护" < r.prior.count a "护")

private theorem lookup_cell {xs : Cells} {key : String × String} {n : Nat}
    (h : xs.lookup key = some n) : (key,n) ∈ xs := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.lookup_cons] at h
    split at h
    · rename_i eq
      exact List.mem_cons.mpr (Or.inl (Prod.ext (beq_iff_eq.mp eq) (Option.some.inj h).symm))
    · exact List.mem_cons_of_mem _ (ih h)

theorem affected_change {r : Read} {a : String} (h : Affected r a) :
    (r.hasDeath || r.spent) = true := by
  rcases h with ⟨live,dead|spent⟩
  · have yes := (List.mem_filter.mp live).2
    have alive := (Bool.and_eq_true_iff.mp yes).1
    exact Bool.or_eq_true_iff.mpr (.inl (List.any_eq_true.mpr ⟨a,dead,alive⟩))
  · have positive : 0 < r.prior.count a "护" := by omega
    unfold Panel.count at positive
    cases lookup : r.prior.counters.lookup (a,"护") with
    | none => simp [lookup] at positive
    | some n =>
      have mem : ((a,"护"),n) ∈ r.prior.counters := lookup_cell lookup
      have debit : r.post.count a "护" < n := by simpa [Panel.count,lookup] using spent
      exact Bool.or_eq_true_iff.mpr (.inr (List.any_eq_true.mpr ⟨_,mem,by simp [debit]⟩))

theorem actual_damage {c : Context} {p : Scope} {ρ : Value} (good : Requirements c p ρ)
    {e : Section} (seen : e ∈ c.events) {r : Read} (point : r ∈ e.body)
    {a : String} (h : Affected r a) :
    ∃ slot, SlotAt p ρ a slot ∧ p.immune r.prior a (p.current r.prior a slot) = false := by
  have here := (good.2.2.1 _ seen).1
  simp only [eventRows,holds_append,holds_flatMap] at here
  have per := here.1.1.2 r (List.mem_filter.mpr ⟨point,affected_change h⟩)
  simp only [deathRows,holds_append] at per
  have hit := per.2 _ (List.mem_map.mpr
    ⟨a,List.mem_filter.mpr ⟨h.1,by simpa using h.2⟩,rfl⟩)
  have yes := ((test_allows _ _ _).mp hit).2
  obtain ⟨slot,atSlot,no⟩ := (role_iff p ρ r.prior a (!p.immune r.prior a ·)).mp yes
  exact ⟨slot,atSlot,by simpa using no⟩

theorem failure_source {c : Context} {p : Scope} {ρ : Value} (good : Requirements c p ρ)
    {e : Section} (seen : e ∈ c.events) (reported : e.has "失败" = true) :
    ∃ r ∈ e.body, ∃ a ∈ r.post.dead, a ∉ r.prior.dead ∧
      ∃ slot, SlotAt p ρ a slot ∧ deathKey p r.prior (p.current r.prior a slot) = true := by
  have here := (good.2.2.1 _ seen).1
  simp only [eventRows,reported,↓reduceIte,holds_append] at here
  obtain ⟨t,hm,x⟩ := some_source here.1.2
  obtain ⟨r,inside,sub⟩ := List.mem_flatMap.mp hm
  obtain ⟨a,fresh,rfl⟩ := List.mem_map.mp sub
  have pos : a ∈ r.post.dead ∧ a ∉ r.prior.dead := by simpa using fresh
  exact ⟨r,(List.mem_filter.mp inside).1,a,pos.1,pos.2,
    (role_iff p ρ r.prior a (deathKey p r.prior)).mp x⟩

theorem no_failure {c : Context} {p : Scope} {ρ : Value} (good : Requirements c p ρ)
    {e : Section} (seen : e ∈ c.events) (closed : e.exit.isSome = true)
    (public : e.has "主人公死亡" = false) (silent : e.has "失败" = false)
    {r : Read} (point : r ∈ e.body) {a : String} (dead : a ∈ r.post.dead)
    (new : a ∉ r.prior.dead) {slot : Slot} (atSlot : SlotAt p ρ a slot) :
    deathKey p r.prior (p.current r.prior a slot) = false := by
  have here := (good.2.2.1 _ seen).1
  have change : r.hasDeath = true := List.any_eq_true.mpr ⟨a,dead,by simp [new]⟩
  simp only [eventRows,silent,closed,public,Bool.false_eq_true,Bool.not_false,Bool.and_self,
    ↓reduceIte,holds_append] at here
  have row := here.1.2 _ (List.mem_map.mpr ⟨_,List.mem_flatMap.mpr
    ⟨r,List.mem_filter.mpr ⟨point,by simp [change]⟩,List.mem_map.mpr
      ⟨a,List.mem_filter.mpr ⟨dead,by simp [new]⟩,rfl⟩⟩,rfl⟩)
  let t := p.atRole r.prior a (deathKey p r.prior)
  change [(t.axis.1,ρ t.axis.1)] ∈ (Factor.unary (e.tag ++ "/312/无失败") t.axis (!t.holds ·)).table.rows at row
  have no := ((Factor.unary_iff _ _ _ _).mp row).2
  cases h : deathKey p r.prior (p.current r.prior a slot) with
  | false => rfl
  | true =>
   have yes := (role_iff p ρ r.prior a (deathKey p r.prior)).mpr ⟨slot,atSlot,h⟩
   change (!t.holds (ρ t.axis.1)) = true at no
   change t.holds (ρ t.axis.1) = true at yes
   simp [yes] at no

theorem dead_friend {c : Context} {p : Scope} {ρ : Value} (good : Requirements c p ρ)
    {s : Section} (atEnd : s ∈ c.ends) (closed : s.exit.isSome = true)
    {a : String} (dead : a ∈ s.start.post.dead) :
    ∃ slot, SlotAt p ρ a slot ∧ (p.current s.start.post a slot = "亲友" ↔
      ∃ r ∈ s.body, r.msg = ("揭示",[a,"亲友"])) := by
  have h := good.2.2.2.1 _ atEnd
  have no : s.exit.isNone = false := by cases e : s.exit <;> simp [e] at closed ⊢
  simp only [endRows,holds_append,deadFriendRows,no,Bool.false_eq_true,↓reduceIte] at h
  have yes := ((test_allows _ _ _).mp (h.1 _ (List.mem_map.mpr ⟨a,dead,rfl⟩))).2
  obtain ⟨slot,found,ok⟩ := (role_iff p ρ s.start.post a _).mp yes
  have eq := beq_iff_eq.mp ok
  exact ⟨slot,found,by simpa [List.any_eq_true] using (show (_ = true ↔ _ = true) from iff_of_eq (congrArg (· = true) eq))⟩

theorem settled_loss {ρ : Value} {tag : String} {observed public : Bool} {ts : List Test}
    (good : Holds ρ (settle tag observed public ts)) :
    observed = true ↔ public = true ∨ ∃ t ∈ ts, t.holds (ρ t.axis.1) = true := by
  cases public with
  | true => simp [settle_iff] at good; simp [good]
  | false =>
    cases observed with
    | true =>
      have h : Holds ρ (someRows tag ts) := good
      exact ⟨fun _ => Or.inr (some_source h), fun _ => rfl⟩
    | false =>
      have bad := (settle_iff _ _ _ _ _).mp good
      simp only [Bool.false_eq_true,↓reduceIte] at bad
      simp only [Bool.false_eq_true,false_or,false_iff]
      rintro ⟨t,mem,h⟩
      rw [(bad t mem).2] at h
      contradiction

end Joint.ModuleSupport
