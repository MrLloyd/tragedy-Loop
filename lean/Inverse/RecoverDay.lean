import Inverse.RecoverDayView

/-! 把原日历恢复为首盘逐日积。重排公开日历时，真实事件、
    当事人和秘密说明随同一行移动，写入生成项时仅将秘密说明置空。 -/
namespace Inverse.RecoverDay
open Lean Rule Rule.Casting Rule.Progress Rule.Space.Safety

private theorem lift_perm {xs : List Entry} {days : List Opening.Day}
    (order : (xs.map Entry.day).Perm days) :
    ∃ ys, xs.Perm ys ∧ ys.map Entry.day = days := by
  generalize eq : xs.map Entry.day = vs at order
  induction order generalizing xs with
  | nil => exact ⟨xs,.refl _,eq⟩
  | cons day _ ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      obtain ⟨rfl,tail⟩ := List.cons.inj eq
      obtain ⟨ys,perm,rfl⟩ := ih tail
      exact ⟨x::ys,.cons _ perm,rfl⟩
  | swap a b vs =>
    match xs with
    | [] | [_] => simp at eq
    | x::y::ys =>
      obtain ⟨rfl,more⟩ := List.cons.inj eq
      obtain ⟨rfl,rfl⟩ := List.cons.inj more
      exact ⟨y::x::ys,.swap _ _ _,rfl⟩
  | trans _ _ ih jh =>
    obtain ⟨ys,perm,mid⟩ := ih eq
    obtain ⟨zs,other,done⟩ := jh mid
    exact ⟨zs,perm.trans other,done⟩

private theorem from_options {m ns} (xs : List Entry)
    (each : ∀ x ∈ xs, x.json ∈ Opening.options m ns x.day) :
    Opening.Picks ((xs.map Entry.day).map (Opening.options m ns)) (xs.map Entry.json) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    exact .cons (each x List.mem_cons_self) (ih (fun y h => each y (List.mem_cons_of_mem _ h)))

theorem picks {r m ns xs ds} (valid : Valid r) (scope : r.lookup "m" = some (.key "模组" m))
    (raw : Stored r xs) (cover : CoversRoster r ns) (order : (xs.map Entry.day).Perm ds) :
    ∃ ys, xs.Perm ys ∧ ys.map Entry.day = ds ∧
      Opening.Picks (ds.map (Opening.options m ns)) (ys.map Entry.json) := by
  obtain ⟨ys,perm,rfl⟩ := lift_perm order
  exact ⟨ys,perm,rfl,from_options ys fun x mem =>
    option valid scope cover (checked valid raw x (perm.mem_iff.mpr mem))⟩

def rosterNames (r : Row) : List String :=
  (Invariant.names r).filterMap fun | .key "卡" n => some n | _ => none

theorem cover {r ns} (sub : rosterNames r ⊆ ns) : CoversRoster r ns :=
  fun _ h => sub (List.mem_filterMap.mpr ⟨_,h,rfl⟩)

/-- 不要求输入日历已排序。任意公开投影排列都可按同一排列恢复真实事件。 -/
theorem from_valid {r} (valid : Valid r) :
    ∃ m xs, r.lookup "m" = some (.key "模组" m) ∧ Stored r xs ∧
      ∀ ds, (xs.map Entry.day).Perm ds → ∀ ns, rosterNames r ⊆ ns →
        ∃ ys, xs.Perm ys ∧ ys.map Entry.day = ds ∧
          Opening.Picks (ds.map (Opening.options m ns)) (ys.map Entry.json) := by
  obtain ⟨xs,values⟩ := stored valid
  have g : grant Casting.schema 0 .now "m" = some scopeT := rfl
  obtain ⟨_,look,typed⟩ := RecoverPlan.legal_field valid g
  obtain ⟨m,rfl⟩ := typed_key typed
  have scope := (visible_lookup g r).symm.trans look
  exact ⟨m,xs,scope,values,fun _ order _ sub => picks valid scope values (cover sub) order⟩

theorem sorted {r m ns xs} (valid : Valid r) (scope : r.lookup "m" = some (.key "模组" m))
    (raw : Stored r xs) (roster : CoversRoster r ns) :
    let days := (xs.map Entry.day).mergeSort (fun a b => a.1 ≤ b.1)
    ∃ ys, xs.Perm ys ∧ ys.map Entry.day = days ∧
      Opening.Picks (days.map (Opening.options m ns)) (ys.map Entry.json) :=
  picks valid scope raw roster (List.mergeSort_perm _ _).symm

end Inverse.RecoverDay
