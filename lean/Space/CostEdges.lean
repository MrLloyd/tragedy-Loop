import Calculus.Laws
import Space.CostProof

namespace Rule.Space.Cost
open Rule.Control Rule.Machine

theorem ok_bind {α β : Type} {a : Result α} {k : α → Result β} {b : β}
    (h : a >>= k = .ok b) : ∃ x, a = .ok x ∧ k x = .ok b := by
  cases a with
  | error => contradiction
  | ok x => exact ⟨x,rfl,h⟩

private theorem filter_aux {α : Type} {f : α → Result Bool} {xs acc out : List α}
    (h : List.filterAuxM f xs acc = .ok out) :
    ∀ x ∈ out, x ∈ xs ∨ x ∈ acc := by
  induction xs generalizing acc with
  | nil => cases h; simp
  | cons a xs ih =>
    rw [List.filterAuxM] at h
    obtain ⟨b,_,rest⟩ := ok_bind h
    intro x hx
    have seen := ih rest x hx
    cases b <;> simp at seen ⊢
    · exact seen.imp_left Or.inr
    · rcases seen with h|h|h
      · exact .inl (.inr h)
      · exact .inl (.inl h)
      · exact .inr h

theorem filter_subset {α : Type} {f : α → Result Bool} {xs out : List α}
    (h : xs.filterM f = .ok out) : out ⊆ xs := by
  unfold List.filterM at h
  obtain ⟨res,ok,rev⟩ := ok_bind h
  change Except.ok res.reverse = Except.ok out at rev
  cases rev
  intro x hx
  exact (filter_aux ok _ (List.mem_reverse.mp hx)).resolve_right (by simp)

theorem unique_mem {α : Type} {k : String} {xs : List α} {x : α}
    (h : Machine.unique k xs = .ok x) : x ∈ xs := by
  match xs with
  | [] => contradiction
  | [a] => cases h; simp
  | _::_::_ => contradiction

theorem auto_offer {lib s env o d b}
    (h : bindOffer lib s env o = .ok (.auto,d,b)) :
    o = .auto ∧ d = .rows [[]] ∧ b = .none := by
  cases o with
  | auto => cases h; exact ⟨rfl,rfl,rfl⟩
  | draw =>
    simp only [bindOffer] at h
    obtain ⟨v,_,h⟩ := ok_bind h
    cases v <;> try contradiction
    split at h <;> cases h
  | select =>
    simp only [bindOffer] at h
    obtain ⟨_,_,h⟩ := ok_bind h
    obtain ⟨_,_,h⟩ := ok_bind h
    obtain ⟨_,_,h⟩ := ok_bind h
    split at h <;> cases h
  | words =>
    simp only [bindOffer] at h
    obtain ⟨_,_,h⟩ := ok_bind h
    obtain ⟨_,_,h⟩ := ok_bind h
    obtain ⟨_,_,h⟩ := ok_bind h
    split at h
    · obtain ⟨_,_,h⟩ := ok_bind h
      split at h <;> cases h
    · contradiction
  | matchRows =>
    simp only [bindOffer] at h
    obtain ⟨_,_,h⟩ := ok_bind h
    obtain ⟨_,_,h⟩ := ok_bind h
    obtain ⟨_,_,h⟩ := ok_bind h
    split at h
    · obtain ⟨_,_,h⟩ := ok_bind h
      split at h
      · obtain ⟨_,_,h⟩ := ok_bind h
        split at h <;> cases h
      · contradiction
    · contradiction

theorem auto_resolved {p s f tail n} (run : resolve p s f tail = .ok n)
    (aut : n.mode = .auto) :
    n.node ∈ p.nodes ∧ n.node.key = f.address ∧ n.node.offer = .auto ∧
    n.tail = tail ∧ n.dom = .rows [[]] ∧ n.binding = .none := by
  unfold resolve at run
  obtain ⟨bs,filtering,h⟩ := ok_bind run
  obtain ⟨node,single,h⟩ := ok_bind h
  have hit := List.mem_filter.mp (filter_subset filtering (unique_mem single))
  obtain ⟨_,_,h⟩ := ok_bind h
  obtain ⟨_,_,h⟩ := ok_bind h
  obtain ⟨⟨m,d,b⟩,chosen,h⟩ := ok_bind h
  simp only [Bind.bind,Except.bind,MonadExceptOf.throw,Pure.pure,Except.pure] at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  cases h
  change m = .auto at aut
  subst m
  obtain ⟨o,dom,bind⟩ := auto_offer chosen
  exact ⟨hit.1,beq_iff_eq.mp hit.2,o,rfl,dom,bind⟩

theorem normalized_auto {p s n} (run : normalize p s = .ok (some n))
    (aut : n.mode = .auto) :
    ∃ f, s.pc = .live (.run f) n.tail ∧ n.node ∈ p.nodes ∧ n.node.key = f.address ∧
      n.node.offer = .auto ∧ n.dom = .rows [[]] ∧ n.binding = .none := by
  cases pc : s.pc with
  | finish => simp [normalize,pc] at run
  | live w ws =>
    cases w with
    | together | resume => simp [normalize,pc] at run
    | run f =>
      cases e : resolve p s f ws with
      | error => simp [normalize,pc,Except.map,e] at run
      | ok r =>
        simp [normalize,pc,Except.map,e] at run
        subst r
        obtain ⟨hn,hk,ho,ht,hd,hb⟩ := auto_resolved e aut
        exact ⟨f,by rw [ht],hn,hk,ho,hd,hb⟩

theorem exit_used {p s n l u} (run : execute p s n l = .ok u) :
    ∃ g exit env, (g,exit) ∈ n.node.effect.exits ∧
      Machine.transfer p.library (restrict p.schema n.node.point (snapshot s)) env n.tail exit = .ok u.pc := by
  unfold execute at run
  obtain ⟨_,_,h⟩ := ok_bind run
  obtain ⟨⟨_,_⟩,_,h⟩ := ok_bind h
  obtain ⟨_,filtered,h⟩ := ok_bind h
  obtain ⟨⟨g,exit⟩,single,h⟩ := ok_bind h
  obtain ⟨pc,transferEq,h⟩ := ok_bind h
  obtain ⟨_,_,h⟩ := ok_bind h
  obtain ⟨_,_,h⟩ := ok_bind h
  cases h
  exact ⟨g,exit,_,filter_subset filtered (unique_mem single),transferEq⟩

end Rule.Space.Cost
