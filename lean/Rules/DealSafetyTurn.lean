import Rules.DealSafetyPairs
namespace Rule.Deal.Evidence
open Casting Rule.Space Rule.Space.Cost

def Reserved (xs : List Token) (p : String) :=
  ∀ id ∈ reusable p (p == "J"), V.pair id handValue ∈ xs.map Token.value

def Intact (xs : List Token) (p : String) :=
  ∀ id ∈ reusable p (p == "J"),
    V.pair id handValue ∈ xs.map Token.value ∨
      ∃ target, V.pair id (location "暗置" (.just target)) ∈ xs.map Token.value

def Owned (p : String) (left : List V) :=
  ∀ id ∈ left, ∃ item, id = V.pair (.key "席" p) item

def Cards (xs : List Token) (p : String) := xs.flatMap (Token.available p)
def Occupied (xs : List Token) := xs.flatMap Token.occupied

theorem owned_from_cards {p xs left} (h : left ⊆ Cards xs p) : Owned p left := by
  intro id mem
  obtain ⟨a,_,hit⟩ := List.mem_flatMap.mp (h mem)
  unfold Token.available at hit
  split at hit
  · rename_i ok
    obtain ⟨same,_⟩ := ok
    subst p
    rw [List.mem_singleton] at hit
    exact ⟨_,hit⟩
  · contradiction

theorem unrelated {p q left id} (owned : Owned p left) (ne : q ≠ p)
    (key : id ∈ reusable q (q == "J")) : id ∉ left := by
  intro hit
  obtain ⟨_,_,rfl,_,_⟩ := rows_certified q id key
  obtain ⟨_,eq⟩ := owned _ hit
  exact ne (V.key.inj (V.pair.inj eq).1).2

theorem others_keep {xs ys : List Token} {p q left right}
    (move : Along (ActionMove left right) (xs.map Token.value) (ys.map Token.value))
    (owned : Owned p left) (ne : q ≠ p) (free : Reserved xs q) : Reserved ys q := by
  intro id key
  obtain ⟨_,mem,_,_,_,eq,rfl,step⟩ := move.forward _ (free id key)
  cases eq
  have same := step.resolve_right (fun h => unrelated owned ne key h.1)
  exact same ▸ mem

theorem still_intact {xs ys : List Token} {p left right}
    (move : Along (ActionMove left right) (xs.map Token.value) (ys.map Token.value))
    (prior : Intact xs p) : Intact ys p := by
  intro id key
  obtain ⟨old,h,whereAt⟩ : ∃ old, V.pair id old ∈ xs.map Token.value ∧
      (old = handValue ∨ ∃ z, old = location "暗置" (.just z)) := by
    rcases prior id key with a|⟨z,b⟩
    · exact ⟨_,a,.inl rfl⟩
    · exact ⟨_,b,.inr ⟨z,rfl⟩⟩
  obtain ⟨_,mem,_,_,dst,eq,rfl,step⟩ := move.forward _ h
  cases eq
  rcases step with rfl|⟨_,z,_,rfl⟩
  · rcases whereAt with rfl|⟨z,rfl⟩
    · exact .inl mem
    · exact .inr ⟨z,mem⟩
  · exact .inr ⟨z,mem⟩

theorem value_injective {a b : Token} (same : a.value = b.value) : a = b := by
  rcases a with ⟨p,x,n,z,o⟩
  rcases b with ⟨q,y,m,w,r⟩
  cases o <;> cases r <;> simp [Token.value,Token.id,Token.location] at same ⊢ <;> simp_all

theorem hidden_subset {xs ys : List Token} {p left right}
    (move : Along (ActionMove left right) (xs.map Token.value) (ys.map Token.value))
    (owned : Owned p left) :
    Occupied ys ⊆ Occupied xs ++ (if p = "J" then [] else right) := by
  intro z hz
  obtain ⟨a,ha,here⟩ := List.mem_flatMap.mp hz
  obtain ⟨_,mem,id,old,dst,eq,act,did⟩ := move.backward a.value (List.mem_map.mpr ⟨a,ha,rfl⟩)
  obtain ⟨b,hb,value⟩ := List.mem_map.mp mem
  rcases did with rfl|⟨selected,whereAt,allowed,rfl⟩
  · have same := value_injective (value.trans (eq.trans act.symm))
    exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨a,same ▸ hb,here⟩)
  · obtain ⟨card,key⟩ := owned id selected
    have leader : a.owner = p := (V.key.inj (V.pair.inj ((V.pair.inj act).1.trans key)).1).2
    unfold Token.occupied at here
    split at here <;> try contradiction
    rename_i hidden
    have different : p ≠ "J" := leader ▸ hidden.2
    rw [if_neg different]
    apply List.mem_append_right
    have pos := (V.pair.inj (V.pair.inj act).2).2
    rw [List.mem_singleton] at here
    unfold Token.location at pos
    cases loc : a.whereAt <;> rw [loc] at pos <;> try contradiction
    cases pos
    simpa [here,loc] using allowed

theorem hidden_limit {xs ys : List Token} {p left right}
    (move : Along (ActionMove left right) (xs.map Token.value) (ys.map Token.value))
    (owned : Owned p left) (one : p ≠ "J" → right.length = 1) :
    (uniq (Occupied ys)).length ≤ (uniq (Occupied xs)).length + (if p = "J" then 0 else 1) := by
  have sub : uniq (Occupied ys) ⊆
      uniq (Occupied xs) ++ (if p = "J" then [] else right) := by
    intro z mem
    have e := hidden_subset move owned ((mem_uniq ..).mp mem)
    simpa using e
  have lower := distinct_lower (nodup_uniq _) sub
  rw [List.length_append] at lower
  by_cases j : p = "J"
  · simpa [j] using lower
  · simpa [j,one j] using lower

end Rule.Deal.Evidence
