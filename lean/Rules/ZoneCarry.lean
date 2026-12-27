import Rules.ZoneFirst
namespace Rule.Zone
open Casting Deal Deal.Evidence Space Space.Cost Space.Safety Machine Invariant

def flatCard (id z : V) (face : String) := V.pair id (location face (.just z))
def showing (x : V) (face : String) := ∃ id z, x = flatCard id z face
def placed (x : V) := showing x "暗置" ∨ showing x "明置"
def physical (x : V) := stowed x ∨ placed x
def suit (m : V) (xs : List V) := Kit m players.reverse (xs.map key) ∧ ∀ x ∈ xs, physical x

def flip (x y : V) :=
  x = y ∨ ∃ id z, x = .pair id (location "暗置" z) ∧ y = .pair id (location "明置" z)
def putBack (x y : V) := x = y ∨ (key x = key y ∧ stowed y)
def saved (x y : V) := key x = key y ∧ (physical x → physical y)

theorem along_weaken {R S : V → V → Prop} {xs ys} (r : Along R xs ys)
    (h : ∀ x y, R x y → S x y) : Along S xs ys := by
  induction r with
  | nil => exact .nil
  | cons a _ ih => exact .cons (h _ _ a) ih

theorem along_keys {R : V → V → Prop} {xs ys} (r : Along R xs ys)
    (h : ∀ x y, R x y → key x = key y) : xs.map key = ys.map key := by
  induction r with
  | nil => rfl
  | cons a _ ih => simp only [List.map_cons,h _ _ a,ih]

theorem suit.extend {m xs ys} (h : suit m xs) (step : Along saved xs ys) : suit m ys := by
  refine ⟨by rw [← along_keys step (fun _ _ r => r.1)]; exact h.1,?_⟩
  intro y hy
  obtain ⟨x,mem,_,p⟩ := step.backward y hy
  exact p (h.2 x mem)

theorem suit.excluded {m xs} (s : suit m (xs.map Token.value)) : outValid xs := by
  intro a ha ex
  have ok := s.2 _ (List.mem_map_of_mem ha)
  rcases ok with ⟨_,spot,eq,_⟩|⟨_,_,eq⟩|⟨_,_,eq⟩
  · cases h : a.whereAt <;> simp [Token.value,Token.location,h,location] at eq ⊢
  all_goals simp [Token.value,flatCard,location,ex] at eq

theorem moved_saved {left right x y} (h : ActionMove left right x y) : saved x y := by
  obtain ⟨i,old,dst,rfl,rfl,e⟩ := h
  refine ⟨rfl,?_⟩
  rcases e with rfl | ⟨_,z,_,rfl⟩
  · exact id
  exact fun _ => .inr (.inl ⟨_,_,rfl⟩)

theorem flipped_saved {x y} (h : flip x y) : saved x y := by
  rcases h with rfl | ⟨i,z,rfl,rfl⟩
  · exact ⟨rfl,id⟩
  refine ⟨rfl,?_⟩
  rintro (⟨_,spot,eq,zone⟩|⟨_,_,eq⟩|⟨_,_,eq⟩)
  · have same : spot = "暗置" := (V.key.inj (V.pair.inj (V.pair.inj eq).2).1).2.symm
    simp [same] at zone
  · unfold flatCard location at eq
    cases eq
    exact .inr (.inr ⟨_,_,rfl⟩)
  · simp [flatCard,location] at eq

theorem returned_saved {x y} (h : putBack x y) : saved x y := by
  rcases h with rfl | ⟨same,gone⟩
  · exact ⟨rfl,id⟩
  exact ⟨same,fun _ => .inl gone⟩

theorem friend_put {x y} (h : Back x y) : putBack x y := by
  rcases h with rfl|⟨_,_,rfl,rfl⟩
  · exact .inl rfl
  exact .inr ⟨rfl,_,"手中",rfl,by simp⟩

theorem flipped {lib s env xs ys} (layout : Holds s xs)
    (run : eval lib s env reveal = .ok (.many .seq entryT ys)) :
    Along flip (xs.map Token.value) ys := by
  unfold reveal at run
  apply collected run (field_now layout)
  intro x mem _ y step
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp mem
  simp [v,zoneName,E.first,E.second,E.key,E.eq,zone,E.pair,Token.value,eval.eq_1,eval.eq_2,
    eval.eq_4,eval.eq_5,eval.eq_6,List.lookup_cons,need,Bind.bind,Except.bind,Pure.pure,
    Except.pure,Binary.apply,Unary.apply] at step
  split at step <;> cases step
  · exact .inr ⟨a.id,a.location,by simp [Token.value,location, *],rfl⟩
  exact .inl rfl

end Rule.Zone
