import Rules.AgreeProduct
namespace Rule.Agree
open Machine Space Space.Cost Space.Safety Deal Deal.Evidence Casting Round

def carries (item : V) (xs : List V) :=
  ∃ a b c d t y, item = .pair a (.pair b (.pair c (.pair d (.pair (.many .seq t xs) y))))
def suitable (P : V → Prop) (item : V) :=
  ∃ xs, carries item xs ∧ ∀ x ∈ xs, P x

theorem unique_carried {x u v} (h : carries x u) (k : carries x v) : u = v := by
  obtain ⟨_,_,_,_,_,_,rfl⟩ := h
  obtain ⟨_,_,_,_,_,_,eq⟩ := k
  cases eq
  rfl

theorem pair_run {lib s env r} {x y : E} (e : eval lib s env (x.pair y) = .ok r) :
    ∃ a b, eval lib s env x = .ok a ∧ eval lib s env y = .ok b ∧ r = .pair a b := by
  rw [E.pair,eval.eq_5] at e
  obtain ⟨_,u,h⟩ := ok_bind e
  obtain ⟨_,v,k⟩ := ok_bind h
  cases k
  exact ⟨_,_,u,v,rfl⟩

theorem one_run {lib s env x y r} (e : eval lib s env (E.one .seq x) = .ok r)
    (mem : Has y r) : eval lib s env x = .ok y := by
  rw [E.one,eval.eq_4] at e
  obtain ⟨_,u,h⟩ := ok_bind e
  cases h
  obtain ⟨_,_,_,eq,m⟩ := mem
  cases eq
  rw [List.mem_singleton] at m
  exact m.symm ▸ u

theorem part_result {lib s env x} {who tags add rem moves extra : E}
    (e : eval lib s env (E.pair who (tags.pair (add.pair (rem.pair (moves.pair extra))))) = .ok x) :
    ∃ value, eval lib s env moves = .ok value ∧
      ∀ t ys, value = .many .seq t ys → carries x ys := by
  obtain ⟨_,_,_,h1,rfl⟩ := pair_run e
  obtain ⟨_,_,_,h2,rfl⟩ := pair_run h1
  obtain ⟨_,_,_,h3,rfl⟩ := pair_run h2
  obtain ⟨_,_,_,h4,rfl⟩ := pair_run h3
  obtain ⟨_,_,hit,_,rfl⟩ := pair_run h4
  refine ⟨_,hit,?_⟩
  rintro t ys rfl
  exact ⟨_,_,_,_,_,_,rfl⟩

theorem still {lib s env x} {who tags add rem extra : E}
    (e : eval lib s env (E.pair who (tags.pair (add.pair (rem.pair (noMoves.pair extra))))) = .ok x) :
    carries x [] := by
  obtain ⟨_,hit,carry⟩ := part_result e
  rw [noMoves,E.empty,eval.eq_1] at hit
  cases hit
  exact carry _ _ rfl

def onlyStill (e : E) :=
  ∀ {lib s env val y}, eval lib s env e = .ok val → Has y val → carries y []

theorem still_collect {name src t} {who tags add rem extra : E} :
    onlyStill (collect name src t (E.pair who (tags.pair (add.pair (rem.pair (noMoves.pair extra)))))) := by
  intro lib s env val y h m
  unfold collect at h
  obtain ⟨_,_,_,_,rfl,_,back⟩ := flat_trace h
  obtain ⟨_,_,_,eq,q⟩ := m
  cases eq
  obtain ⟨_,_,_,⟨_,_,_,run⟩,mem⟩ := back y q
  exact still (one_run run ⟨_,_,_,rfl,mem⟩)

theorem still_flat {name src t body} (rest : onlyStill body) :
    onlyStill (flat name src t body) := by
  intro lib s env val y h m
  obtain ⟨_,_,_,_,rfl,_,back⟩ := flat_trace h
  obtain ⟨_,_,_,eq,q⟩ := m
  cases eq
  obtain ⟨_,_,_,⟨_,_,_,run⟩,mem⟩ := back y q
  exact rest run ⟨_,_,_,rfl,mem⟩

theorem combined {lib s env row P} (h : AllGood (suitable P) row)
    {x} (input : eval lib s env x = .ok row) :
    ∃ xs, eval lib s env (jointMoves x) = .ok (.many .seq locT xs) ∧ ∀ z ∈ xs, P z := by
  classical
  obtain ⟨t,vs,rfl,ok⟩ := h
  let parts (w : V) := if h : suitable P w then Classical.choose h else []
  have spec (w : V) (hw : w ∈ vs) : carries w (parts w) ∧ ∀ z ∈ parts w, P z := by
    simp only [parts,dif_pos (ok w hw)]
    exact Classical.choose_spec (ok w hw)
  refine ⟨vs.flatMap parts,?_,?_⟩
  · unfold jointMoves
    refine flat_rows (encode := id) (xs := vs) (a := t) (by simpa using input) ?_
    intro w hw prior
    obtain ⟨a,b,c,d,t,y,eq⟩ := (spec w hw).1
    refine ⟨t,?_⟩
    simp only [jointData,v,E.second,E.first,eval.eq_2,eval.eq_4,List.lookup_cons,beq_self_eq_true,id]
    rw [show need _ (some w) = Except.ok (V.pair a (.pair b (.pair c (.pair d (.pair (.many .seq t (parts w)) y))))) from congrArg Except.ok eq]
    rfl
  · intro z hz
    obtain ⟨w,hw,k⟩ := List.mem_flatMap.mp hz
    exact (spec w hw).2 _ k

end Rule.Agree
