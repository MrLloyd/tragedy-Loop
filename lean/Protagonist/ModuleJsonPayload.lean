import Protagonist.ModuleJsonProof

namespace Joint.Fourth.Wire
open Lean Rule SlotRelation CastStage CastWire
set_option maxRecDepth 24000
set_option maxHeartbeats 3000000

variable {g : Input} {b : Seed} {d : Digits} {cap i : Nat} {j u : Json}

def datesAt (mode : Bool) (d : Digits) := d.ordered.map (fun entry => order mode 3 (asJson entry))
def namesAt (mode : Bool) (g : Input) (d : Digits) := d.ns.map (fun k => order mode 3 (cardJson g d k))

theorem get_array {j : Json} {k : String} {xs : List Json}
    (look : j.getObjVal? k = .ok (Json.arr xs.toArray)) :
    (do let .ok (.arr a) := j.getObjVal? k | throw ("冲突 " ++ k)
        return a.toList : Rule.Result (List Json)) = .ok xs := by rw [look];rfl

theorem payload (b : Seed) (g : Input) (d : Digits) (mode : Bool) :
    let j := order mode 5 (d.json b g)
    j.getObjVal? "x" = .ok (.arr (g.p.x.map toJson).toArray) ∧
      j.getObjVal? "calendar" = .ok (.arr (datesAt mode d).toArray) ∧
      j.getObjVal? "roster" = .ok (.arr (namesAt mode g d).toArray) := by
  have row : d.ns.map (Make.cardJson g.roster.board (d.roles g)) = d.ns.map (cardJson g d) := rfl
  have clean (xs : List Json) :
      (xs.toArray.map (reinsert 3)) = (xs.map (reinsert 3)).toArray := by simp
  have norm : (g.p.x.map toJson).map (reinsert 3) = (g.p.x.map toJson) := by
    rw [List.map_map];rfl
  simp only [Digits.json,row,days,Digits.ordered,jsons,datesAt,namesAt,array_json]
  cases b.d <;> cases mode <;> simp +decide only [CastWire.cmp,Json.mkObj,List.forIn_cons,List.forIn_nil,Id.pure_eq,Id.bind_eq,Id.run,
    List.cons_append,List.nil_append,List.map_nil,List.map_cons,Option.toList_none,Option.toList_some,
    RBNode.insert,RBNode.ins,RBNode.isRed,RBNode.balance1,RBNode.balance2,RBNode.setBlack,
    Bool.false_eq_true,↓reduceIte,RBNode.fold,order,reinsert,clean,norm,List.map_map] <;>
    exact ⟨rfl,rfl,rfl⟩

end Joint.Fourth.Wire
