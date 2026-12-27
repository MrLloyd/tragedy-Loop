import Proof.Batch
namespace Forward

private theorem bind_ok {α β : Type} {x : Except String α} {f : α → Except String β} {z : β}
    (h : (x >>= f) = .ok z) : ∃ y, x = .ok y ∧ f y = .ok z := by
  cases x with
  | error => contradiction
  | ok a => exact ⟨a,rfl,h⟩

def TokenSafe (c : Config) (ts : List (Key × Nat)) :=
  (∀ p ∈ ts, p.1.1 ∈ c.entities ∨ (p.1.1 ∈ boards ∧ p.1.2 = "密" ∧ p.2 ≤ 3)) ∧
  ((ts.filter (·.1.2 == "护")).map Prod.snd).sum ≤ 1

private theorem cell_safe (a kind : String) (v : Nat) (p : Key × Nat)
    (hz : a ∈ boards)
    (e : (if boundCell (a,kind) v == 0 then none else some ((a,kind),boundCell (a,kind) v)) = some p) :
    p.1.1 ∈ boards ∧ p.1.2 = "密" ∧ p.2 ≤ 3 := by
  split at e
  · contradiction
  rename_i hn
  cases Option.some.inj e
  refine ⟨hz,?_,(board_bound (a,kind) v hz).1⟩
  apply Classical.byContradiction
  intro h
  exact hn (beq_iff_eq.mpr ((board_bound (a,kind) v hz).2 h))

theorem balances_safe (c : Config) (b : Board) (lim : Limits) (q : Bag)
    (ts : List (Key × Nat)) (ok : balances c b lim q = .ok ts) : TokenSafe c ts := by
  unfold balances at ok
  obtain ⟨tx,_,after⟩ := bind_ok ok
  dsimp only at after
  split at after
  · contradiction
  rename_i allowed
  obtain ⟨_,_,ret⟩ := bind_ok after
  simp only [Pure.pure,Except.pure,Except.ok.injEq] at ret
  subst ts
  constructor
  · intro p hp
    obtain ⟨k,hk,e⟩ := List.mem_filterMap.mp hp
    obtain ⟨a,ha,ka⟩ := List.mem_flatMap.mp hk
    obtain ⟨kind,_,rfl⟩ := List.mem_map.mp ka
    rcases List.mem_append.mp ha with hc|hz
    · have h : ∀ n : Nat, (if n == 0 then none else some ((a,kind),n)) = some p → p.1.1 ∈ c.entities := by
        intro n he
        split at he
        · contradiction
        cases Option.some.inj he
        exact hc
      exact Or.inl (h _ e)
    · exact Or.inr (cell_safe a kind _ p hz e)
  · exact Nat.le_of_not_gt allowed

theorem living_in_board (c : Config) (b : Board) (safe : b.safe c) (a : String)
    (h : a ∈ b.live) : a ∈ c.entities ∧ b.position a ≠ "候场" := by
  obtain ⟨inLoc,live⟩ := List.mem_filter.mp h
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp inLoc
  refine ⟨(safe.2.1 p hp).1,?_⟩
  intro hz
  simp [Board.living,hz,boards] at live

theorem commit_preserves_board (c : Config) (b : Board) (lim : Limits)
    (rs : List Request) (out : Commit) (safe : b.safe c)
    (ok : commit c b lim rs = .ok out) : out.board.safe c := by
  unfold commit settle at ok
  obtain ⟨ts,ht,h⟩ := bind_ok ok
  simp only [Pure.pure,Except.pure,Except.ok.injEq] at h
  subst out
  have ⟨htok,hguard⟩ := balances_safe _ _ _ _ _ ht
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ := safe
  refine ⟨h1,h2,?_,htok,hguard,h6,h7,h8,h9,?_⟩
  · intro a ha
    rcases List.mem_append.mp ha with existing|new
    · exact h3 a (List.mem_filter.mp existing).1
    · exact living_in_board c b ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ a
        (List.mem_filter.mp new).1
  · simpa [meterAfter] using h10
end Forward
