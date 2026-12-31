import Protagonist.ModuleJsonPayload

namespace Joint.Fourth.Wire
open Lean Rule SlotRelation CastStage CastWire
set_option maxRecDepth 24000
set_option maxHeartbeats 3000000

variable {g : Input} {b : Seed} {d : Digits} {cap i : Nat} {j u : Json}

theorem successful (dec : Decoded b g cap i d) (mode : Bool) :
    Casting.decode (order mode 5 (d.json b g)) = .ok (expected b g d) := by
  unfold Casting.decode
  refine next () ?_ ?_
  · simp only [Digits.json]
    cases b.d <;> cases mode <;> simp +decide only [CastWire.cmp,Json.mkObj,List.forIn_cons,List.forIn_nil,Id.pure_eq,Id.bind_eq,Id.run,
    List.cons_append,List.nil_append,List.map_nil,List.map_cons,Option.toList_none,Option.toList_some,
    RBNode.insert,RBNode.ins,RBNode.isRed,RBNode.balance1,RBNode.balance2,RBNode.setBlack,
    Bool.false_eq_true,↓reduceIte,RBNode.fold,order,reinsert] <;> rfl
  dsimp only
  rw [extra_field]
  dsimp only
  refine next () ?_ ?_
  · obtain ⟨n,c,t,loc,a,y,eq⟩ := parameters dec
    rw [eq]
    simp only [supplied]
    cases mode <;> simp +decide only [CastWire.cmp,Json.mkObj,List.forIn_cons,List.forIn_nil,Id.pure_eq,Id.bind_eq,Id.run,
    List.cons_append,List.nil_append,List.map_nil,List.map_cons,Option.toList_none,Option.toList_some,
    RBNode.insert,RBNode.ins,RBNode.isRed,RBNode.balance1,RBNode.balance2,RBNode.setBlack,
    Bool.false_eq_true,↓reduceIte,RBNode.fold,order,reinsert] <;> rfl
  have cols := payload b g d mode
  refine next (g.p.x.map toJson) (get_array cols.1) ?_
  refine next (g.p.x.map (V.key "规则")) ?_ ?_
  · apply map_rows; intro x; rfl
  refine next (datesAt mode d) (get_array cols.2.1) ?_
  refine next (d.ordered.map day) ?_ ?_
  · unfold datesAt
    apply map_rows
    rintro ⟨num,title,note,event,actor⟩
    cases mode <;> rfl
  refine next (namesAt mode g d) (get_array cols.2.2) ?_
  refine next (d.ns.map (card g (d.given g))) ?_ ?_
  · unfold namesAt
    apply map_rows
    intro k
    rw [sent_card,actual_card]
    generalize (d.given g).lookup k = rr
    generalize (if k == "手下" then none else g.roster.board.lookup k) = loc
    cases rr with
    | none => cases loc <;> cases mode <;> rfl
    | some slot =>
      obtain ⟨front,back,src⟩ := slot
      have clean : (Array.map (reinsert 1) (List.map toJson src).toArray) = (List.map toJson src).toArray := by
        have eq := source_order src
        rw [reinsert] at eq
        exact Json.arr.inj eq
      cases loc <;> cases back <;> cases mode <;>
        simp only [order,encodedCard,Option.map_some,Option.getD_some,faceJson] <;>
        simp +decide only [CastWire.cmp,Json.mkObj,List.forIn_cons,List.forIn_nil,Id.pure_eq,Id.bind_eq,Id.run,
    List.cons_append,List.nil_append,List.map_nil,List.map_cons,Option.toList_none,Option.toList_some,
    RBNode.insert,RBNode.ins,RBNode.isRed,RBNode.balance1,RBNode.balance2,RBNode.setBlack,
    Bool.false_eq_true,↓reduceIte,RBNode.fold,order,reinsert,clean,encodedCard,Option.map_some,Option.getD_some,faceJson] <;>
        (try erw [clean]) <;>
        apply source_map (xs:=src) <;> first | rfl | (rintro ⟨_,_⟩;rfl)

  refine next (other g d.ex) ?_ ?_
  · apply extra_map
    all_goals obtain ⟨n,c,tar,loc,a,y,eq⟩ := parameters dec
    all_goals rw [eq]; simp only [supplied]
    all_goals cases mode <;> simp +decide only [CastWire.cmp,Json.mkObj,List.forIn_cons,List.forIn_nil,Id.pure_eq,Id.bind_eq,Id.run,
    List.cons_append,List.nil_append,List.map_nil,List.map_cons,Option.toList_none,Option.toList_some,
    RBNode.insert,RBNode.ins,RBNode.isRed,RBNode.balance1,RBNode.balance2,RBNode.setBlack,
    Bool.false_eq_true,↓reduceIte,RBNode.fold,order,reinsert]
    all_goals first | (cases g.p.b <;> rfl) | (cases tar <;> rfl) | (cases g.p.added <;> rfl) |
      (cases c <;> rfl) | (cases loc <;> rfl) | (cases n <;> rfl) | (cases a <;> rfl) |
      (cases y <;> rfl) | (cases g.p.y2 <;> rfl)
  simp only [Digits.json,expected]
  cases b.d <;> cases mode <;> simp +decide only [CastWire.cmp,Json.mkObj,List.forIn_cons,List.forIn_nil,Id.pure_eq,Id.bind_eq,Id.run,
    List.cons_append,List.nil_append,List.map_nil,List.map_cons,Option.toList_none,Option.toList_some,
    RBNode.insert,RBNode.ins,RBNode.isRed,RBNode.balance1,RBNode.balance2,RBNode.setBlack,
    Bool.false_eq_true,↓reduceIte,RBNode.fold,order,reinsert] <;> rfl

end Joint.Fourth.Wire
