import Protagonist.CastWireFields
namespace Joint.CastWire
open Lean Rule CastStage SlotRelation
variable {s : Seed} {g : Input} {d : Digits} {cap i : Nat}

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem decoded_row {r : Row} (dec : Decoded s g cap i d)
    (h : Casting.decode (d.json s g) = .ok r) :
    r = expected s g d := by
  have dflag : ((d.json s g).getObjVal? "d").toOption.isSome = s.d.isSome := by
    simp only [Digits.json]
    cases s.d <;> simp +decide only [cmp,Json.mkObj,List.forIn_cons,List.forIn_nil,Id.pure_eq,Id.bind_eq,Id.run,
   List.cons_append,List.nil_append,List.map_nil,List.map_cons,Option.toList_none,Option.toList_some,
   RBNode.insert,RBNode.ins,RBNode.isRed,RBNode.balance1,RBNode.balance2,RBNode.setBlack,
   Bool.false_eq_true,↓reduceIte] <;> rfl
  unfold Casting.decode at h
  simp only [SlotBridge.bindOK] at h
  obtain ⟨_,_,h⟩ := h
  split at h <;> try contradiction
  rename_i ex e
  simp only [SlotBridge.bindOK] at h
  obtain ⟨_,_,x,X,xs,Xs,y,Y,ys,Ys,z,Z,zs,Zs,a,A,b,B,c,C,l,L,w,W,u,U,m,M,t,T,p,P,f,F,H⟩ := h
  have values :
      ex = d.ex ∧ x = g.p.x.map toJson ∧ y = Make.calendarJson d.ds d.dates ∧
      z = d.ns.map (cardJson g d) ∧ b = V.key "模组" s.m ∧ c = V.n 4 ∧ l = V.n s.talk ∧
      w = V.key "文本" "" ∧ u = V.n s.loops ∧ m = V.n s.days ∧ t = vNat s.d ∧
      p = V.key "文本" "" ∧ f = V.key "规则" g.p.y := by
    revert e X Y Z B C L W U M T P F
    simp only [Digits.json,jsons]
    simp only [array_json]
    cases s.d <;> simp +decide only [cmp,Json.mkObj,List.forIn_cons,List.forIn_nil,Id.pure_eq,Id.bind_eq,Id.run,
   List.cons_append,List.nil_append,List.map_nil,List.map_cons,Option.toList_none,Option.toList_some,
   RBNode.insert,RBNode.ins,RBNode.isRed,RBNode.balance1,RBNode.balance2,RBNode.setBlack,
   Bool.false_eq_true,↓reduceIte]
    all_goals
      intro e X Y Z B C L W U M T P F
      exact ⟨Except.ok.inj e.symm,Except.ok.inj X.symm,Except.ok.inj Y.symm,
        Except.ok.inj Z.symm,Except.ok.inj B.symm,Except.ok.inj C.symm,Except.ok.inj L.symm,
        Except.ok.inj W.symm,Except.ok.inj U.symm,Except.ok.inj M.symm,Except.ok.inj T.symm,
        Except.ok.inj P.symm,Except.ok.inj F.symm⟩
  obtain ⟨ex',x',y',z',b',c',l',w',u',m',t',p',f'⟩ := values
  have x'' : xs = g.p.x.map (V.key "规则") := by
    rw [x'] at Xs
    refine Except.ok.inj (Xs.symm.trans (map_rows ?_ _))
    intro k; rfl
  have y'' : ys = d.ordered.map day := by
    rw [y',days] at Ys
    refine Except.ok.inj (Ys.symm.trans (map_rows ?_ _))
    intro k; rfl
  rw [z'] at Zs
  have z'' : zs = d.ns.map (card g (d.given g)) := by
    refine Except.ok.inj (Zs.symm.trans (map_rows ?_ _))
    intro k
    rw [sent_card,actual_card]
    generalize (d.given g).lookup k = rr
    generalize (if k == "手下" then none else g.roster.board.lookup k) = loc
    cases rr with
    | none => cases loc <;> rfl
    | some slot =>
      obtain ⟨front,back,src⟩ := slot
      cases loc <;> cases back <;> apply source_map (xs := src) <;> first | rfl | (rintro ⟨_,_⟩; rfl)

  have a' : a = other g d.ex := by
    rw [ex'] at A
    refine Except.ok.inj (A.symm.trans (extra_map ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_))
    all_goals obtain ⟨n,cp,tar,loc,loop,dayN,eq⟩ := parameters dec
    all_goals rw [eq]; simp +decide only [supplied,cmp,Json.mkObj,List.forIn_cons,List.forIn_nil,Id.pure_eq,Id.bind_eq,Id.run,
   List.cons_append,List.nil_append,List.map_nil,List.map_cons,Option.toList_none,Option.toList_some,
   RBNode.insert,RBNode.ins,RBNode.isRed,RBNode.balance1,RBNode.balance2,RBNode.setBlack,
   Bool.false_eq_true,↓reduceIte]
    · cases g.p.b <;> rfl
    · cases tar <;> rfl
    · cases g.p.added <;> rfl
    · cases cp <;> rfl
    · cases loc <;> rfl
    · cases n <;> rfl
    · cases loop <;> rfl
    · cases dayN <;> rfl
    · cases g.p.y2 <;> rfl
  have row := Except.ok.inj H
  rw [dflag,b',c',l',w',u',m',t',p',f',x'',y'',z'',a'] at row
  exact row.symm

end Joint.CastWire
