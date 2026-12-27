import Rules.ZonePlay
namespace Rule.Zone
open Casting Deal Deal.Evidence Space Space.Cost Space.Safety Machine Invariant Round

def team (i : V) := key i == V.key "席" "J"
def Clear (xs : List V) := ∀ i z f, flatCard i z f ∉ xs
def Dark (xs : List V) := ∀ i z f, flatCard i z f ∈ xs → f = "暗置"
def HasProof (w : List V) (i z : V) := ∃ slots, proofRow slots i ∈ w ∧ z ∈ slots

structure Book (xs w : List V) : Prop where
  marks : uniqueKeys w
  shown : ∀ i ∈ w.map key, ∃ z f, flatCard i z f ∈ xs
  proved : ∀ i z f, flatCard i z f ∈ xs → HasProof w i z
  unique : ∀ i j z f g, flatCard i z f ∈ xs → flatCard j z g ∈ xs → team i = team j → i = j

theorem blank {xs} (a : Clear xs) : Book xs [] :=
  ⟨by simp [uniqueKeys], by simp,fun i z f h => False.elim (a i z f h),
    fun i _ z f _ h => False.elim (a i z f h)⟩

theorem injective {xs : List V} (uniq : uniqueKeys xs) {x y} (a : x ∈ xs) (b : y ∈ xs)
    (same : key x = key y) : x = y := by
  obtain ⟨i,h⟩ := List.mem_iff_getElem?.mp a
  obtain ⟨j,k⟩ := List.mem_iff_getElem?.mp b
  have lt : i < (xs.map key).length := by simpa using (List.getElem?_eq_some_iff.mp h).choose
  have eq := List.getElem?_inj (j := j) lt uniq (by simp [h,k,same])
  subst j
  exact Option.some.inj (h.symm.trans k)

theorem card_in_hand {p xs i} (m : i ∈ Cards xs p) : ∃ dest, V.pair i (location "手中" dest) ∈ xs.map Token.value := by
  obtain ⟨a,ma,hit⟩ := List.mem_flatMap.mp m
  unfold Token.available at hit
  split at hit <;> try contradiction
  rename_i hand
  rw [List.mem_singleton] at hit
  subst i
  exact ⟨a.location,List.mem_map.mpr ⟨a,ma,by simp [Token.value,hand.2,location]⟩⟩

theorem new_card {xs w p left right places} (h : Book (xs.map Token.value) w)
    (good : ∀ x ∈ xs.map Token.value, physical x)
    (u : uniqueKeys (xs.map Token.value)) (choice : Choice xs p left right places) :
    ∀ i ∈ left, i ∉ w.map key := by
  intro i mem used
  obtain ⟨z,f,hf⟩ := h.shown i used
  obtain ⟨v,mv⟩ := card_in_hand (choice.cards mem)
  have eq := injective u hf mv rfl
  have face : f = "手中" := (V.key.inj (V.pair.inj (V.pair.inj eq).2).1).2
  have actual := good _ hf
  rcases actual with ⟨_,_,e,_⟩|⟨_,_,e⟩|⟨_,_,e⟩ <;> simp [flatCard,location,face] at e

theorem concat_unique {a b : List V} (ua : a.Nodup) (ub : b.Nodup)
    (sep : ∀ x ∈ b, x ∉ a) : (a ++ b).Nodup := by
  induction a with
  | nil => exact ub
  | cons x xs ih =>
    obtain ⟨miss,nd⟩ := List.nodup_cons.mp ua
    apply List.nodup_cons.mpr
    refine ⟨fun hx => ?_,ih nd (fun y hy j => sep y hy (List.mem_cons_of_mem _ j))⟩
    exact (List.mem_append.mp hx).elim miss (fun m => sep x m (List.mem_cons_self ..))

theorem sent_from {xs ys left right i z f}
    (move : Along (SentRow left right) xs ys) (m : flatCard i z f ∈ ys) :
    flatCard i z f ∈ xs ∨ SameIndex left right i z ∧ f = "暗置" := by
  obtain ⟨_,hx,_,_,_,rfl,e,k⟩ := move.backward _ m
  unfold flatCard at e
  cases e
  rcases k with ⟨eq,_⟩|⟨z',pair,eq⟩
  · exact .inl (by rw [flatCard,eq]; exact hx)
  · unfold location at eq; cases eq; exact .inr ⟨pair,rfl⟩

theorem picks_team {xs p left right places i}
    (c : Choice xs p left right places) (hi : i ∈ left) : team i = (p == "J") := by
  obtain ⟨_,rfl⟩ := owned_from_cards c.cards i hi
  apply Bool.eq_iff_iff.mpr
  simp [team,key]

theorem forbidden {xs : List Token} {i z} (hx : flatCard i z "暗置" ∈ xs.map Token.value)
    (hero : team i = false) : z ∈ Occupied xs := by
  obtain ⟨a,mem,eq⟩ := List.mem_map.mp hx
  have ident : a.id = i := (V.pair.inj eq).1
  have no : a.owner ≠ "J" := by simpa [←ident,team,Token.id,key] using hero
  have dark : a.spot = "暗置" := (V.key.inj (V.pair.inj (V.pair.inj eq).2).1).2
  have there : a.location = .just z := (V.pair.inj (V.pair.inj eq).2).2
  apply List.mem_flatMap.mpr
  refine ⟨a,mem,?_⟩
  cases e : a.whereAt <;> simp [Token.location,e] at there
  simp [Token.occupied,no,dark,e,there]

end Rule.Zone
