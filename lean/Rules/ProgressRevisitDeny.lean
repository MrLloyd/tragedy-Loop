import Rules.ProgressRevisitMeter

namespace Rule.Friendly.Evidence.Gift
open Space Safety Cost Machine Casting Round Deal Deal.Evidence
open Rule.Progress (Transit Leg same_pc transit path_front stops nearby stableField)
set_option maxRecDepth 12000
set_option maxHeartbeats 1400000


theorem reoffer {s t : State} (verified : verify program = .ok ())
    (left : Complete program.schema (snapshot s)) (right : Complete program.schema (snapshot t))
    (paid : Changed s t) (eq : ∀ k ∈ menuFields, s.now.lookup k = t.now.lookup k) :
    (sample t).owner = (sample s).owner ∧ (sample t).rows = (sample s).rows := by
  have src := real_sample verified left
  have dst := real_sample verified right
  obtain ⟨seen,old⟩ := leader_read src
  obtain ⟨arrived,new⟩ := leader_read dst
  have visible := current_visible eq
  have same : (sample t).owner = (sample s).owner := Except.ok.inj
    ((arrived.symm.trans (rotate_agrees (visible "leader" (by decide)).symm _)).trans seen)
  refine ⟨same,?_⟩
  have a := src.choices
  have b := dst.choices
  have site : locate "G7.可声明" menuLib =
      some (⟨"G7.可声明","使用者及内调",queryT,seqT choiceT,offered⟩,offersLib) := by rfl
  rw [old] at a
  rw [new,same] at b
  obtain ⟨q,e,fst⟩ := extracted site a
  obtain ⟨q',e',snd⟩ := extracted site b
  simp [v,eval.eq_2,need] at e e'
  subst q
  subst q'
  obtain ⟨name,key,ne⟩ := which_user verified left
  have user : OutsideJ [("使用者及内调",(sample s).owner.pair (.null keyT))] :=
    ⟨name,_,ne,by unfold firstUser at key; rw [key,List.lookup_cons]; rfl⟩
  obtain ⟨meter,flip⟩ := changed_menu paid eq
  rw [menu_same visible meter flip stable_offered user] at fst
  have rows := (V.many.inj (Except.ok.inj (snd.symm.trans fst))).2.2
  let unpack : V → Pair := fun v => match v with
    | .pair x y => (x,y)
    | _ => (v,v)
  have law : unpack ∘ encoded = id := by funext x; rfl
  have sameRows := congrArg (List.map unpack) rows
  simpa only [List.map_map,law,List.map_id] using sameRows

theorem gate_open {s : State} (verified : verify program = .ok ())
    (full : Complete program.schema (snapshot s)) (stage : s.now.lookup "phase" = some (.key "文本" "6"))
    {mark} (last : s.now.lookup "friendRejected" = some (.just mark))
    {x rest fresh} (row : Witness (atPoint s 200) x ((sample s).owner.pair rest) fresh)
    (high : fresh.c.wm → 30 ≤ fresh.c.now.ex) : fresh.gate = true := by
  obtain ⟨name,key,ne⟩ := which_user verified full
  unfold firstUser at key
  have phase := (Log.now_lookup s (k := "phase") (by decide)).trans stage
  have last' := (Log.now_lookup s (k := "friendRejected") (by decide)).trans last
  let env := itemValues x ((sample s).owner.pair rest) []
  have a : eval menuLib (atPoint s 200) env ((f "phase").eq (txt "6")) = .ok (.b true) := by
    rw [E.eq,eval.eq_5,field_now phase,txt,E.key,eval.eq_1]
    simp [Bind.bind,Except.bind,Pure.pure,Except.pure,Binary.apply]
  have b : eval menuLib (atPoint s 200) env (isJ ownerExpr) = .ok (.b false) := by
    simp [env,itemValues,ownerExpr,v,isJ,E.eq,E.key,seat,E.first,eval.eq_5,eval.eq_4,eval.eq_1,
      eval.eq_2,List.lookup_cons,need,Bind.bind,Except.bind,Pure.pure,Except.pure,Binary.apply,Unary.apply,key,ne]
  have c : eval menuLib (atPoint s 200) env (present (f "friendRejected")) = .ok (.b true) := by
    rw [present,eval.eq_4,field_now last'];rfl
  have h := V.b.inj (Except.ok.inj ((row.gate []).symm.trans
    (test_eval a b c (row.wm []) (row.slot []))))
  rw [h]
  cases flag : fresh.c.wm
  · simp
  · simp [Nat.not_lt_of_ge (high flag)]

theorem marked {s m d : State} {x : Pair}
    (real : Real (atPoint s 200) (sample s))
    (stage : m.now.lookup "phase" = some (.key "文本" "6"))
    (eq : m.now.lookup "leader" = s.now.lookup "leader")
    (declared : m.now.lookup "activeUse" = some (.just x.2))
    (rejected : Rejected m d) :
    d.now.lookup "friendRejected" = some (.just (.pair (.n m.log.length) ((sample s).key x))) := by
  obtain ⟨env,val,ev,look⟩ := rejected.dated
  obtain ⟨a,b,e,own,used⟩ := Log.dated ev
  have read := (visible201 m (k := "phase") (by decide)).trans stage
  have lead := leader_actual real eq (show grant program.schema 201 .now "leader" =
    some (.opt Deal.seatT) by decide +kernel) env
  have six : eval program.library (atPoint m 201) env ((f "phase").eq (txt "6")) =
      .ok (.b true) := by
    rw [E.eq,eval.eq_5,field_now read,txt,E.key,eval.eq_1]
    simp [Bind.bind,Except.bind,Pure.pure,Except.pure,Binary.apply]
  rw [actorSeat,chooser,Death.eval_cond six,if_pos rfl] at own
  have ae : a = firstUser s := Except.ok.inj (own.symm.trans lead)
  rw [active,Casting.get,eval.eq_5,field_now ((visible201 m (by decide)).trans declared)] at used
  change (eval program.library (atPoint m 201) env emptyUse >>= fun z =>
    Binary.apply .getD (.just x.2) z) = .ok b at used
  obtain ⟨_,_,h⟩ := ok_bind used
  cases h
  rw [look,e,ae]
  rfl

end Rule.Friendly.Evidence.Gift
