import Protagonist.ModuleNotice

/-! 轮末、轮初和跨轮授牌的扩域。WM.R11 遗忘候选附参时，
    允许读不到备用主线，这时仅撤去备用主线的约束。 -/
namespace Joint.ModuleSupport
open Support

variable {p q : Scope} {ρ σ : Value} {c : Context} {s : Section}

theorem same_append {a b a' b' : List Factor} (one : Holds ρ a → Holds σ a')
    (two : Holds ρ b → Holds σ b') (good : Holds ρ (a ++ b)) : Holds σ (a' ++ b') :=
  (holds_append _ _ _).mpr (And.imp one two ((holds_append _ _ _).mp good))

theorem Transfer.guarded (h : Transfer p q ρ σ) {k : String} {b : Bool}
    (good : Holds ρ [guardRow k b]) : Holds σ [guardRow k b] := by
  simpa only [holds_one,guard_allows,h.guard] using good

private theorem public_same (h : Wider p q) (c : Context) (s : Section) (y : String) :
    publicLoss c p s y = publicLoss c q s y := by
  simp only [publicLoss,h.plan]

private theorem parallel_individual (h : Transfer p q ρ σ) (c : Context) (b : Panel) (y : String) :
    Parallel ρ σ (individualLoss c p b y) (individualLoss c q b y) := by
  simp only [individualLoss,h.plan,h.names]
  apply Parallel.append
  · exact .mapped (fun a _ => h.role a b _ _ (fun _ => rfl))
  · split <;> first
    | exact Parallel.nil
    | exact Parallel.mapped (fun a _ => h.role a b _ _ (fun _ => rfl))
    | exact Parallel.mapped (fun a _ => h.slot a _ _ (fun _ => rfl))
    | exact Parallel.mapped (fun a _ => h.slot a _ _ (fun _ => by simp only [h.toWider.initial]))

private theorem later_y (h : Wider p q) (c : Context) (b : Panel) :
    actualY c p b = actualY c q b ∨ actualY c q b = none := by
  simp only [actualY,h.plan]
  split
  · rcases h.extras with eq|eq
    · cases q.plan.y2 <;> simp [eq,optionText]
    · exact Or.inl (by rw [eq])
  · exact Or.inl rfl

private theorem end_friend (h : Transfer p q ρ σ)
    (good : Holds ρ (deadFriendRows p s)) : Holds σ (deadFriendRows q s) := by
  unfold deadFriendRows at good ⊢
  refine same_cases (fun _ => empty_rows) ?_ good
  simp only [holds_map]
  intro old a mem
  apply Same.positive _ (old a mem)
  exact h.role _ _ _ _ (fun _ => rfl)

theorem Transfer.ends (h : Transfer p q ρ σ)
    (good : Holds ρ (endRows c p s)) : Holds σ (endRows c q s) := by
  simp only [endRows,h.names] at good ⊢
  refine same_append (end_friend h) (same_cases (fun _ => empty_rows) ?_) good
  intro old
  rcases later_y h.toWider c s.start.post with eq|none
  · rw [eq] at old
    cases read : actualY c q s.start.post with
    | none => exact empty_rows
    | some y =>
      rw [read] at old
      simp only [public_same h.toWider c s y] at old
      exact same_cases (fun _ => empty_rows) ((parallel_individual h c _ y).settle_kept h) old
  · rw [none]; exact empty_rows

theorem Transfer.grants (h : Transfer p q ρ σ)
    (good : Holds ρ (grantRows c p s)) : Holds σ (grantRows c q s) := by
  simp only [grantRows,h.mode,h.plan,h.names] at good ⊢
  refine same_append (same_cases (fun _ => empty_rows) (same_cases (fun _ => empty_rows) ?_))
    (same_cases (fun _ => empty_rows) ?_) good
  · apply Parallel.settle_kept _ h
    apply Parallel.append
    · exact .mapped (fun _ _ => h.slot _ _ _ (fun _ => by rw [h.toWider.dealt]))
    · split
      · exact .mapped (fun _ _ => h.slot _ _ _ (fun _ => by rw [h.toWider.dealt]))
      · exact .nil
  · apply Parallel.settle_kept _ h
    exact .mapped (fun _ _ => h.slot _ _ _ (fun _ => by rw [h.toWider.dealt]))

theorem Transfer.starts (h : Transfer p q ρ σ)
    (good : Holds ρ (startRows c p s)) : Holds σ (startRows c q s) := by
  simp only [startRows,h.mode,h.plan,h.names] at good ⊢
  refine same_append (same_append (same_append h.grants (same_cases (fun _ => empty_rows) h.guarded))
    (same_cases (fun _ => empty_rows) h.guarded)) ?_ good
  simp only [holds_flatMap]
  intro old row mem
  obtain ⟨z,n⟩ := row
  specialize old (z,n) mem
  refine same_cases ?_ (same_append ?_ ?_) old
  all_goals
    apply Parallel.someRows_kept _ (h.sources _)
    exact .mapped (fun _ _ => h.slot _ _ _ (fun _ => by simp only [h.toWider.initial]))

theorem Transfer.all (h : Transfer p q ρ σ) (calendar : CalendarReads c p q ρ σ)
    (days : ∀ e ∈ c.events, Nonempty (DayRead p q ρ σ e.date e.code))
    (live : ∀ e ∈ c.events, ∀ r, InBatch e r → ∀ a ∈ r.prior.living, p.options a ≠ [])
    (good : Requirements c p ρ) : Requirements c q σ := by
  refine ⟨h.cover good.1,?_,?_,fun s mem => h.ends (good.2.2.2.1 s mem),
    fun s mem => h.starts (good.2.2.2.2 s mem)⟩
  · intro r mem
    obtain ⟨identity,place,ll⟩ := good.2.1 _ mem
    exact ⟨h.identity calendar identity,h.placement place,h.ll ll⟩
  · intro e mem
    obtain ⟨day⟩ := days e mem
    obtain ⟨event,fake⟩ := good.2.2.1 _ mem
    exact ⟨h.events day (live e mem) event,h.fake c day fake⟩

end Joint.ModuleSupport
