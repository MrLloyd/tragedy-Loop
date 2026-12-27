import Rules.ZoneBook
namespace Rule.Zone
open Casting Deal Deal.Evidence Space Space.Cost Space.Safety Machine Invariant Round

theorem Book.more {xs ys w p left right places} (old : Book (xs.map Token.value) w)
    (good : ∀ x ∈ xs.map Token.value, physical x) (u : uniqueKeys (xs.map Token.value))
    (dark : Dark (xs.map Token.value)) (host : p = "J" → Clear (xs.map Token.value))
    (choice : Choice xs p left right places)
    (move : Along (SentRow left right) (xs.map Token.value) ys) :
    Book ys (w ++ evidence left places) ∧ Dark ys := by
  have keys : (w ++ evidence left places).map key = w.map key ++ left := by
    rw [List.map_append,evidence,List.map_map]
    change w.map key ++ left.map id = _
    rw [List.map_id]
  have sep := new_card old good u choice
  have apart {i j z f} (a : flatCard i z f ∈ xs.map Token.value)
      (b : SameIndex left right j z) (eq : team i = team j) : False := by
    by_cases j : p = "J"
    · exact host j _ _ _ a
    have h : team i = false := eq.trans ((picks_team choice b.parts.1).trans (by simp [j]))
    have face := dark _ _ _ a
    subst f
    exact choice.excludes _ b.parts.2 (by simp only [used,if_neg j]; exact forbidden a h)
  refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
  · unfold uniqueKeys
    rw [keys]
    exact concat_unique old.marks choice.fresh sep
  · intro i hi
    rw [keys] at hi
    rcases List.mem_append.mp hi with prior|sel
    · obtain ⟨z,f,hf⟩ := old.shown _ prior
      obtain ⟨_,mem,_,_,_,eq,rfl,how⟩ := move.forward _ hf
      unfold flatCard at eq; cases eq
      rcases how with ⟨rfl,_⟩|⟨_,_,rfl⟩ <;> exact ⟨_,_,mem⟩
    · obtain ⟨_,a⟩ := card_in_hand (choice.cards sel)
      obtain ⟨_,mem,_,_,_,eq,rfl,how⟩ := move.forward _ a
      cases eq
      rcases how with ⟨_,no⟩|⟨z,_,rfl⟩
      · contradiction
      exact ⟨z,"暗置",mem⟩
  · intro i z f hf
    rcases sent_from move hf with prior|⟨sel,_⟩
    · obtain ⟨slots,seen,ok⟩ := old.proved _ _ _ prior
      exact ⟨slots,List.mem_append_left _ seen,ok⟩
    exact ⟨places,List.mem_append_right _ (List.mem_map_of_mem sel.parts.1),choice.valid sel.parts.2⟩
  · intro i j z f g a b eq
    rcases sent_from move a with x|⟨x,_⟩ <;> rcases sent_from move b with y|⟨y,_⟩
    · exact old.unique _ _ _ _ _ x y eq
    · exact False.elim (apart x y eq)
    · exact False.elim (apart y x eq.symm)
    exact x.one choice.unique y
  · intro i z f hf
    exact (sent_from move hf).elim (dark i z f) And.right

theorem flip_from {xs ys i z f} (move : Along flip xs ys) (m : flatCard i z f ∈ ys) :
    ∃ g, flatCard i z g ∈ xs := by
  obtain ⟨_,hx,e⟩ := move.backward _ m
  rcases e with rfl|⟨_,_,rfl,eq⟩
  · exact ⟨_,hx⟩
  · unfold flatCard location at eq; cases eq; exact ⟨_,hx⟩

theorem Book.flip_all {xs ys w} (old : Book xs w) (move : Along flip xs ys) : Book ys w := by
  refine ⟨old.marks,?_,?_,?_⟩
  · intro i h
    obtain ⟨z,f,shown⟩ := old.shown i h
    obtain ⟨_,m,e⟩ := move.forward _ shown
    rcases e with rfl|⟨_,_,eq,rfl⟩
    · exact ⟨_,_,m⟩
    unfold flatCard location at eq; cases eq
    exact ⟨_,_,m⟩
  · intro i z f m
    obtain ⟨_,h⟩ := flip_from move m
    exact old.proved _ _ _ h
  · intro i j z f g a b eq
    obtain ⟨_,x⟩ := flip_from move a
    obtain ⟨_,y⟩ := flip_from move b
    exact old.unique _ _ _ _ _ x y eq

theorem vacant_is_clear {xs : List V} (h : ∀ x ∈ xs, stowed x) : Clear xs := by
  intro i z f hx
  obtain ⟨_,_,eq,_⟩ := h _ hx
  cases eq

theorem Clear.granted {xs ys} (a : Clear xs) (move : Along Back xs ys) : Clear ys := by
  intro i z f m
  obtain ⟨_,mem,h⟩ := move.backward _ m
  rcases h with rfl|⟨_,_,_,e⟩
  · exact a _ _ _ mem
  cases e

end Rule.Zone
