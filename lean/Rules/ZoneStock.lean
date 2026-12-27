import Rules.ZoneKit
import Rules.AnswerTable
namespace Rule.Zone
open Casting Deal Deal.Evidence Space Space.Cost Space.Safety Machine Invariant

def stowed (x : V) := ∃ id spot, x = .pair id (location spot (.null placeT)) ∧
    spot ∈ ["手中","库存","已用","除外"]
def Pack (m : V) (active : List String) (xs : List V) :=
  Kit m active (xs.map key) ∧ ∀ x ∈ xs, stowed x
def older (a : Token) :=
  if bonus a.face then
    [if a.spot = "除外" then a.value else .pair a.id (location "库存" (.null placeT))]
  else []

theorem stock_rows {lib s env xs} (held : Holds s xs) :
    eval lib s env stock = .ok (.many .seq entryT (xs.flatMap older)) := by
  unfold stock
  apply flat_rows (field_now held)
  intro a _ prev
  refine ⟨entryT,?_⟩
  by_cases hope : a.face = "希望+1" <;> by_cases despair : a.face = "绝望+1" <;>
    by_cases away : a.spot = "除外" <;>
    simp [klist,kindOf,v,zoneName,zone,vacant,E.first,E.second,E.eq,E.has,E.pair,E.key,
      E.empty,E.one,eval.eq_1,eval.eq_2,eval.eq_4,eval.eq_5,eval.eq_6,List.lookup_cons,need,
      Bind.bind,Except.bind,Pure.pure,Except.pure,Binary.apply,Unary.apply,Token.value,Token.id,
      bonus,older,hope,despair,away,location,V.ty,Token.location,entryT,whereT,zoneT,placeT,
      instanceT,actionT,Deal.seatT]
  all_goals cases a.whereAt <;> rfl

theorem stock_ids (xs : List Token) :
    (xs.flatMap older).map key = ((xs.map Token.value).map key).filter special := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    by_cases ex : a.spot = "除外" <;> cases e : bonus a.face <;>
      simp only [List.flatMap_cons,List.map_append,ih,List.map_cons,List.filter_cons,
        older,key,Token.value,Token.id,special,e,ex,Bool.false_eq_true,if_true,if_false] <;>
      simp [List.map_map]

def outValid (xs : List Token) := ∀ a ∈ xs, a.spot = "除外" → a.whereAt = none

theorem stock_pack {m xs active} (prior : Kit m active ((xs.map Token.value).map key))
    (clear : outValid xs) : Pack m [] (xs.flatMap older) := by
  refine ⟨by rw [stock_ids]; exact prior.stock,?_⟩
  intro x h
  obtain ⟨a,mem,part⟩ := List.mem_flatMap.mp h
  unfold older at part
  split at part <;> try contradiction
  rw [List.mem_singleton] at part
  subst x
  split
  · rename_i ex
    exact ⟨a.id,"除外",by simp [Token.value,location,Token.location,clear a mem ex,ex],by simp⟩
  · exact ⟨a.id,"库存",rfl,by simp⟩

theorem Pack.extend {p m active xs} (old : Pack m active xs) (hp : p ∈ players) (fresh : p ∉ active) :
    Pack m (p::active) (xs ++ starts p (m == .key "模组" "AHR")) := by
  refine ⟨?_,?_⟩
  · rw [List.map_append,starts,List.map_map]
    have eq : key ∘ inHands = id := by funext v; rfl
    rw [eq,List.map_id]
    exact old.1.base hp fresh
  intro x h
  rcases List.mem_append.mp h with prior|new
  · exact old.2 _ prior
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp new
  exact ⟨i,"手中",rfl,by simp⟩

theorem Pack.more {p m active xs} (old : Pack m active xs) (hp : p ∈ players) :
    Pack m active (inHands (ident p (granted p) (count p (xs.map key)+1)) :: xs) := by
  refine ⟨old.1.issue hp,?_⟩
  intro x h
  rcases List.mem_cons.mp h with rfl|h
  · exact ⟨_, "手中",rfl,by simp⟩
  · exact old.2 x h

end Rule.Zone
