import Rules.DealSafetyGraph

namespace Rule.Deal.Evidence
open Casting Rule.Space Rule.Space.Safety Rule.Space.Cost Machine

def ReadyDeck (xs : List Token) :=
  (∀ p ∈ players, Reserved xs p) ∧ (∀ v ∈ xs.map Token.value, Visible v)

def Turn (s : State) (a b c : String) :=
  (["J",a,b,c].Nodup ∧ ["J",a,b,c] ⊆ players) ∧
  PointOwner s Round.leader a ∧ PointOwner s (.call "G5.轮值" (.n 1)) b ∧
    PointOwner s (.call "G5.轮值" (.n 2)) c

def At (s : State) (xs : List Token) : Stage → Prop
  | .outside => True
  | .ready => ReadyDeck xs
  | .one => ∃ a b c, Turn s a b c ∧ Daily xs [a,b,c] 0
  | .two => ∃ a b c, Turn s a b c ∧ Daily xs [b,c] 1
  | .three => ∃ a b c, Turn s a b c ∧ Daily xs [c] 2
  | .laid => Daily xs [] 3
  | .revealed => (∀ p ∈ players, BeforeReturn (xs.map Token.value) p) ∧
      (∀ y ∈ xs.map Token.value, Visible y)

def ReadyAt (s : State) (k : String) := ∃ xs, Holds (snapshot s) xs ∧ At s xs (stage k)

theorem reserve_new {lib s env xs}
    (run : eval lib s env dealt = .ok (.many .seq entryT (xs.map Token.value))) : ReadyDeck xs := by
  refine ⟨?_,dealt_clean run _ _ _ rfl⟩
  intro p hp id h
  obtain ⟨_,_,_,eq,mem⟩ := dealt_contains run hp h
  cases eq
  exact mem

theorem reserve_recovered {lib s env xs ys}
    (layout : Holds s xs) (visible : ∀ v ∈ xs.map Token.value, Visible v)
    (prior : ∀ p ∈ players, BeforeReturn (xs.map Token.value) p)
    (run : eval lib s env returnZones = .ok (.many .seq entryT (ys.map Token.value))) :
    ReadyDeck ys := by
  refine ⟨?_,recover_clean layout visible run⟩
  intro p hp id h
  obtain ⟨_,_,_,eq,mem⟩ := return_has layout (prior p hp) run id h
  cases eq
  exact mem

def Back (x y : V) :=
  y = x ∨ ∃ key spot, x = .pair key spot ∧ y = .pair key handValue

theorem grant_back {lib s env xs ys} (layout : Holds s xs)
    (run : eval lib s env Friendly.returning = .ok (.many .seq entryT ys)) :
    Along Back (xs.map Token.value) ys := by
  rw [Friendly.returning,eval.eq_6] at run
  obtain ⟨_,_,k⟩ := ok_bind run
  split at k <;> try contradiction
  split at k
  · apply collected k (field_now layout)
    intro x mem prev y h
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp mem
    rw [eval.eq_6] at h
    obtain ⟨_,_,h⟩ := ok_bind h
    split at h <;> try contradiction
    split at h
    · right
      refine ⟨_,_,rfl,?_⟩
      simp [v,inHand,E.first,E.pair,vacant,zone,E.key,Token.value,eval.eq_1,eval.eq_2,
        eval.eq_4,eval.eq_5,List.lookup_cons,need,Bind.bind,Except.bind,Pure.pure,Except.pure,
        Unary.apply,Binary.apply] at h
      exact h.symm
    · left
      simpa [v,eval.eq_2,List.lookup_cons,need] using h.symm
  · rw [field_now layout] at k
    cases k
    suffices ∀ zs, Along Back zs zs from this _
    intro zs
    induction zs with
    | nil => exact .nil
    | cons _ _ ih => exact .cons (.inl rfl) ih

theorem reserve_granted {lib s env xs ys} (layout : Holds s xs) (prior : ReadyDeck xs)
    (run : eval lib s env Friendly.returning = .ok (.many .seq entryT (ys.map Token.value))) :
    ReadyDeck ys := by
  have relation := grant_back layout run
  constructor
  · intro p hp id key
    obtain ⟨y,mem,h⟩ := relation.forward _ (prior.1 p hp id key)
    rcases h with rfl|⟨_,_,same,rfl⟩
    · exact mem
    · cases same; exact mem
  · intro v mem
    obtain ⟨x,hx,h⟩ := relation.backward _ mem
    rcases h with rfl|⟨_,_,_,rfl⟩
    · exact prior.2 _ hx
    · simp [Visible,handValue,location]

theorem wired_calls (checked : verify Round.program = .ok ()) :
    Linked Round.program.library "G6.发牌" "_单位" dealt ∧
    Linked Round.program.library "G6.翻开" "_单位" reveal ∧
    Linked Round.program.library "G6.回收" "_单位" returnZones ∧
    Linked Round.program.library "G7.回手" "_单位" Friendly.returning := by
  refine ⟨?_,?_,?_,?_⟩
  · exact installed (d := pureDef "G6.发牌" (.many .seq entryT) dealt)
      checked (.inr (.inl (List.mem_iff_getElem?.mpr ⟨2,rfl⟩)))
  · exact installed (d := pureDef "G6.翻开" (.many .seq entryT) reveal)
      checked (.inl (List.mem_iff_getElem?.mpr ⟨5,rfl⟩))
  · exact installed (d := pureDef "G6.回收" (.many .seq entryT) returnZones)
      checked (.inl (List.mem_iff_getElem?.mpr ⟨6,rfl⟩))
  · have node := fixture (Round.placeAt "后手放置" "放置0" "3" (seat "J")) (List.mem_cons_self ..)
    refine registered (d := pureDef "G7.回手" (.many .seq entryT) Friendly.returning)
      checked node ?_
    apply List.mem_append_left
    unfold Round.roots
    have row : pureDef "G7.回手" (.many .seq entryT) Friendly.returning ∈ Friendly.library :=
      List.mem_iff_getElem?.mpr ⟨9,rfl⟩
    repeat' first | exact List.mem_append_right _ row | apply List.mem_append_left

end Rule.Deal.Evidence
