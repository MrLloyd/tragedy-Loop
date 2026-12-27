import Finite.Retry

namespace Rule.Retry

/-- 输入是完整前缀，不缓存拒绝集。U 覆盖当前条件段的所有声明键，不是当下未拒绝的菜单。 -/
def available (c : Context) (h : List Record) (u : List V) :=
  u.filter fun k => !(scan c (some k) h)

def room (c : Context) := if c.wm then 30 - c.now.ex else 0

abbrev Budget := Nat × Nat × Nat

def budget (slots : List V) (c : Context) (h : List Record) (u : List V) : Budget :=
  (slots.length, room c, (available c h u).length)

/-- 当 WM 发生拒绝时加的是实际值，非 WM 不变。 -/
def afterRefusal (c : Context) : Context :=
  if c.wm then {c with now := {c.now with ex := c.now.ex + 1}} else c

theorem same_after (c : Context) (bound : c.wm → 30 ≤ c.now.ex) :
    same (afterRefusal c) = same c := by
  funext r
  apply Bool.eq_iff_iff.mpr
  rw [same_iff, same_iff]
  cases hm : c.wm
  · simp [afterRefusal, hm]
  · have hx := bound hm
    simp [afterRefusal, hm, Nat.min_eq_right hx, Nat.min_eq_right (show 30 ≤ c.now.ex + 1 by omega)]

theorem scan_after (c : Context) (bound : c.wm → 30 ≤ c.now.ex)
    (k : Option V) (h : List Record) :
    scan (afterRefusal c) k h = scan c k h := by
  have hfun : update (afterRefusal c) k = update c k := by
    funext b r
    simp only [update, same_after c bound]
  simp only [scan, hfun]

def Neutral (c : Context) (xs : List Record) : Prop :=
  ∀ r ∈ xs, same c r ∧ r.refused = none

theorem neutral_append (c : Context) (k : V) (h xs : List Record) (hs : Neutral c xs) :
    scan c (some k) (h ++ xs) = scan c (some k) h := by
  simp only [scan, List.foldl_append]
  generalize h.foldl _ false = a
  induction xs generalizing a with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨he, hr⟩ := hs r (by simp)
    rw [List.foldl_cons, ih (fun q hq => hs q (by simp [hq]))]
    simp [update, he, hr]

/-- 允许声明、私信及步骤尾分别占原始边，前后中性日志不影响预算。 -/
theorem refusal_left (c : Context) (bound : c.wm → 30 ≤ c.now.ex)
    (h pre post : List Record) (u : List V) (k : V)
    (hpre : Neutral c pre) (hpost : Neutral (afterRefusal c) post) :
    available (afterRefusal c)
      (h ++ pre ++ [⟨(afterRefusal c).now, some k⟩] ++ post) u =
    (available c h u).filter (fun q => !(q == k)) := by
  unfold available
  rw [List.filter_filter]
  apply List.filter_congr
  intro q _
  rw [neutral_append _ _ _ _ hpost, scan_snoc, scan_after _ bound, neutral_append _ _ _ _ hpre]
  by_cases he : q = k <;> simp [update, same_point, he, Bool.not_or, Bool.and_comm]

theorem refusal_decreases (c : Context) (h pre post : List Record)
    (slots u : List V) (k : V) (hk : k ∈ u) (ok : keep c h (ask k))
    (hpre : Neutral c pre) (hpost : Neutral (afterRefusal c) post) :
    WellFoundedRelation.rel
      (budget slots (afterRefusal c)
        (h ++ pre ++ [⟨(afterRefusal c).now, some k⟩] ++ post) u)
      (budget slots c h u) := by
  unfold budget
  apply Prod.Lex.right
  by_cases hb : c.wm → 30 ≤ c.now.ex
  · have hr : room (afterRefusal c) = room c := by
      cases hm : c.wm
      · simp [afterRefusal, hm]
      · have := hb hm
        simp [afterRefusal, hm, room]
        omega
    rw [hr]
    apply Prod.Lex.right
    rw [refusal_left _ hb _ _ _ _ _ hpre hpost]
    apply List.length_filter_lt_length_iff_exists.mpr
    refine ⟨k, List.mem_filter.mpr ⟨hk, ?_⟩, by simp⟩
    cases hs : scan c (some k) h
    · rfl
    · rw [no_retry c h k hb hs] at ok
      contradiction
  · apply Prod.Lex.left
    change room (afterRefusal c) < room c
    cases hm : c.wm <;> simp [hm, room, afterRefusal] at * <;> omega

theorem completion_decreases (slots : List V) (k : V) (hk : k ∈ slots)
    (c c' : Context) (h h' : List Record) (u u' : List V) :
    WellFoundedRelation.rel (budget (slots.erase k) c' h' u') (budget slots c h u) := by
  apply Prod.Lex.left
  change (slots.erase k).length < slots.length
  rw [List.length_erase_of_mem hk]
  exact Nat.sub_lt (List.length_pos_of_mem hk) (by decide)

end Rule.Retry
