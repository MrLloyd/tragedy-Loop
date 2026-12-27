import Rules.DealSafetyFresh

namespace Rule.Deal.Evidence
open Casting Rule.Space Rule.Space.Safety

structure Daily (xs : List Token) (waiting : List String) (prior : Nat) : Prop where
  free : ∀ p ∈ waiting, Reserved xs p
  kept : ∀ p ∈ players, Intact xs p
  occupied : (uniq (Occupied xs)).length ≤ prior

theorem daily_start {xs waiting}
    (valid : waiting ⊆ players) (available : ∀ p ∈ players, Reserved xs p)
    (clear : ∀ v ∈ xs.map Token.value, Visible v) : Daily xs waiting 0 := by
  refine ⟨fun p hp => available p (valid hp),fun p hp id h => .inl (available p hp id h),?_⟩
  simp [no_occupied clear,uniq]

theorem daily_from_deal {σ pt lib env types path s waiting}
    (full : Complete σ s) (closed : Closed σ pt lib) (fit : Fits env types)
    (typed : infer σ pt lib types path dealt = .ok (.many .seq entryT))
    (valid : waiting ⊆ players) :
    ∃ xs : List Token, eval lib (restrict σ pt s) env dealt = .ok (.many .seq entryT (xs.map Token.value)) ∧
      Daily xs waiting 0 := by
  obtain ⟨xs,run,_⟩ := deal_total full closed fit typed
  refine ⟨xs,run,daily_start valid ?_ (dealt_clean run _ _ _ rfl)⟩
  intro p hp id h
  obtain ⟨_,_,_,e,m⟩ := dealt_contains run hp h
  cases e
  exact m

theorem daily_after {xs ys : List Token} {p waiting prior left right}
    (daily : Daily xs (p::waiting) prior) (different : p ∉ waiting)
    (choice : left ⊆ Cards xs p) (one : p ≠ "J" → right.length = 1)
    (move : Along (ActionMove left right) (xs.map Token.value) (ys.map Token.value)) :
    Daily ys waiting (prior + if p = "J" then 0 else 1) := by
  have owned := owned_from_cards choice
  refine ⟨?_,fun q h => still_intact move (daily.kept q h),?_⟩
  · intro q h
    exact others_keep move owned (fun e => different (e ▸ h))
      (daily.free q (List.mem_cons_of_mem _ h))
  · exact Nat.le_trans (hidden_limit move owned one) (Nat.add_le_add_right daily.occupied _)

theorem daily_place {xs p waiting prior σ pt lib s path left right}
    (daily : Daily xs (p::waiting) prior) (different : p ∉ waiting)
    (full : Complete σ s) (closed : Closed σ pt lib)
    (typed : infer σ pt lib [("放置",playT)] path placeZones = .ok (.many .seq entryT))
    (layout : Holds (restrict σ pt s) xs)
    (cards : Elements left instanceT) (places : Elements right placeT)
    (choice : left ⊆ Cards xs p) (same : left.length = right.length)
    (one : p ≠ "J" → right.length = 1) :
    ∃ ys : List Token, eval lib (restrict σ pt s) (playEnv left right) placeZones =
      .ok (.many .seq entryT (ys.map Token.value)) ∧
      Daily ys waiting (prior + if p = "J" then 0 else 1) := by
  have fit : Fits (playEnv left right) [("放置",playT)] :=
    extend (vacuous []) _ (pair (valid_seq cards) (valid_seq places))
  obtain ⟨_,run,t⟩ := eval_total (complete_reads full _) closed fit typed
  obtain ⟨rows,rfl,good⟩ := typed_many t
  obtain ⟨ys,rfl⟩ := decode_entries good
  exact ⟨ys,run,daily_after daily different choice one (place_along layout same run)⟩

theorem daily_reveal {xs prior σ pt lib s path types env} (daily : Daily xs [] prior)
    (full : Complete σ s) (closed : Closed σ pt lib) (fit : Fits env types)
    (typed : infer σ pt lib types path reveal = .ok (.many .seq entryT))
    (layout : Holds (restrict σ pt s) xs) :
    ∃ ys : List Token, eval lib (restrict σ pt s) env reveal =
      .ok (.many .seq entryT (ys.map Token.value)) ∧
      (∀ p ∈ players, BeforeReturn (ys.map Token.value) p) ∧
      (∀ y ∈ ys.map Token.value, Visible y) := by
  obtain ⟨_,run,t⟩ := eval_total (complete_reads full _) closed fit typed
  obtain ⟨rows,rfl,good⟩ := typed_many t
  obtain ⟨ys,rfl⟩ := decode_entries good
  have relation := reveal_rows layout run
  exact ⟨ys,run,fun p hp => ready_after_reveal relation (daily.kept p hp),revealed_clean relation⟩

theorem daily_recover {σ pt lib env types path s xs waiting}
    (full : Complete σ s) (closed : Closed σ pt lib) (fit : Fits env types)
    (typed : infer σ pt lib types path returnZones = .ok (.many .seq entryT))
    (layout : Holds (restrict σ pt s) xs)
    (ready : ∀ p ∈ players, BeforeReturn (xs.map Token.value) p)
    (clear : ∀ y ∈ xs.map Token.value, Visible y)
    (valid : waiting ⊆ players) :
    ∃ ys : List Token, eval lib (restrict σ pt s) env returnZones =
      .ok (.many .seq entryT (ys.map Token.value)) ∧ Daily ys waiting 0 := by
  obtain ⟨ys,run,_⟩ := recover_total full closed fit typed layout ready
  refine ⟨ys,run,daily_start valid ?_ (recover_clean layout clear run)⟩
  intro p hp id h
  obtain ⟨_,_,_,e,m⟩ := return_has layout (ready p hp) run id h
  cases e
  exact m

theorem daily_lower {xs p waiting prior} (daily : Daily xs (p::waiting) prior)
    (within : prior ≤ 2) : Stocked xs p ∧ Earlier xs p := by
  refine ⟨stocked_of_records (daily.free p (by simp)),?_⟩
  by_cases j : p = "J"
  · simp [Earlier,used,j,uniq]
  · simp [Earlier,used,j]
    exact Nat.le_trans daily.occupied within

end Rule.Deal.Evidence
