import Rules.DealSafetyGive

namespace Rule.Deal.Evidence
open Casting Rule.Space Rule.Space.Safety Rule.Space.Cost

def limitedPart : V → List V
  | .pair side (.pair face (.pair _ (.pair (.b true) _))) => [.pair side face]
  | _ => []

def limitedValues := actionRows.flatMap limitedPart
def limitedT := Ty.pair (.key "阵营") actionT

private def isAction : V → Bool
  | .pair (.key "阵营" _) (.pair (.key "牌" _) (.pair _ (.pair (.b _) _))) => true
  | _ => false

private theorem all_actions : actionRows.all isAction = true := by decide +kernel

theorem limited_rows (lib : Library) (s : Snapshot) (env : Row) :
    eval lib s env limitedCards = .ok (.many .seq limitedT limitedValues) := by
  unfold limitedCards limitedValues
  apply flat_rows (encode := id) (a := Constants.actionT)
  · rw [eval.eq_1,List.map_id]
    rfl
  intro row hx vs
  have good := List.all_eq_true.mp all_actions row hx
  unfold isAction at good
  split at good <;> try contradiction
  rename_i side kind copies once metadata
  refine ⟨limitedT,?_⟩
  cases once <;>
    simp [limitedPart,v,limited,E.first,E.second,E.pair,E.one,E.empty,
      eval.eq_1,eval.eq_2,eval.eq_4,eval.eq_5,eval.eq_6,List.lookup_cons,need,
      Bind.bind,Except.bind,Pure.pure,Except.pure,Unary.apply,Binary.apply,V.ty,limitedT,actionT]

def faction (p : String) := if p = "J" then "J" else "H"

theorem unlimited (p : String) (x : V) (hx : x ∈ reusable p (p == "J")) :
    ∃ name, x = baseId p name ∧ name ≠ "希望+1" ∧
      V.pair (.key "阵营" (faction p)) (.key "牌" name) ∉ limitedValues := by
  by_cases j : p = "J"
  · subst p
    simp [reusable] at hx
    rcases hx with rfl|rfl|rfl
    · exact ⟨"竖向移动",rfl,by decide,by simp [faction,limitedValues,limitedPart,actionRows,Constants.actions]⟩
    · exact ⟨"不安+1",rfl,by decide,by simp [faction,limitedValues,limitedPart,actionRows,Constants.actions]⟩
    · exact ⟨"横向移动",rfl,by decide,by simp [faction,limitedValues,limitedPart,actionRows,Constants.actions]⟩
  · simp [reusable,j] at hx
    exact ⟨"禁止密谋",hx,by decide,by simp [faction,j,limitedValues,limitedPart,actionRows,Constants.actions]⟩

end Rule.Deal.Evidence

namespace Rule.Deal.Evidence
open Casting Rule.Space Rule.Space.Safety Rule.Space.Cost

def location (spot : String) (whereAt : V) := V.pair (.key "牌区" spot) whereAt

def BeforeReturn (xs : List V) (owner : String) :=
  ∀ id ∈ reusable owner (owner == "J"),
    V.pair id handValue ∈ xs ∨ ∃ place, V.pair id (location "明置" place) ∈ xs

theorem boolean_eq {lib s env l r v} (ok : eval lib s env (E.eq l r) = .ok v) :
    ∃ b, v = .b b := by
  rw [E.eq,eval.eq_5] at ok
  obtain ⟨_,_,ok⟩ := ok_bind ok
  obtain ⟨_,_,ok⟩ := ok_bind ok
  rw [Binary.apply] at ok
  cases ok
  exact ⟨_,rfl⟩

theorem return_has {lib s env xs owner result}
    (layout : s.now.lookup "zones" = some (.many .seq entryT xs))
    (before : BeforeReturn xs owner)
    (run : eval lib s env returnZones = .ok result) :
    ∀ id ∈ reusable owner (owner == "J"), Has (.pair id handValue) result := by
  intro id mem
  obtain ⟨name,rfl,notHope,free⟩ := unlimited owner id mem
  rw [returnZones,eval.eq_7,limited_rows] at run
  obtain ⟨_,h,run⟩ := ok_bind run
  cases h
  rw [eval.eq_7] at run
  obtain ⟨_,e,run⟩ := ok_bind run
  obtain ⟨single,rfl⟩ := boolean_eq e
  unfold collect at run
  have hit := before _ mem
  obtain ⟨dst,member,known⟩ : ∃ dst, V.pair (baseId owner name) dst ∈ xs ∧
      (dst = handValue ∨ ∃ place, dst = location "明置" place) := by
    rcases hit with hh|⟨x,hx⟩
    · exact ⟨_,hh,.inl rfl⟩
    · exact ⟨_,hx,.inr ⟨x,rfl⟩⟩
  refine flat_has run (field_now layout) ?_ member
  intro prev value step
  refine ⟨.seq,entryT,[.pair (baseId owner name) handValue],?_,by simp⟩
  have sideVal : (if owner = "J" then (.ok (.key "阵营" "J") : Result V) else .ok (.key "阵营" "H")) =
      .ok (.key "阵营" (faction owner)) := by unfold faction; split <;> rfl
  rcases known with rfl|⟨loc,rfl⟩ <;> cases single <;>
    simp [v,recovery,both,kindOf,zoneName,holder,side,isJ,seat,action,zone,vacant,E.first,E.second,
      E.key,E.eq,E.has,E.pair,E.one,E.b,eval.eq_1,eval.eq_2,eval.eq_4,eval.eq_5,eval.eq_6,
      List.lookup_cons,need,Bind.bind,Except.bind,Pure.pure,Except.pure,Unary.apply,Binary.apply,
      location,baseId,handValue,sideVal,notHope,free] at step <;>
    exact step.symm

theorem recover_total {σ pt lib env types path s xs}
    (full : Complete σ s) (closed : Closed σ pt lib) (fit : Fits env types)
    (typed : infer σ pt lib types path returnZones = .ok (.many .seq entryT))
    (layout : (restrict σ pt s).now.lookup "zones" = some (.many .seq entryT xs))
    (ready : ∀ p ∈ players, BeforeReturn xs p) :
    ∃ ys : List Token, eval lib (restrict σ pt s) env returnZones =
      .ok (.many .seq entryT (ys.map Token.value)) ∧ ∀ p ∈ players, Stocked ys p := by
  obtain ⟨v,run,t⟩ := eval_total (complete_reads full _) closed fit typed
  obtain ⟨rows,rfl,good⟩ := typed_many t
  obtain ⟨ys,rfl⟩ := decode_entries good
  refine ⟨ys,run,?_⟩
  intro p player
  apply stocked_of_records
  intro id mem
  obtain ⟨_,_,_,eq,hit⟩ := return_has layout (ready p player) run id mem
  cases eq
  exact hit

end Rule.Deal.Evidence
