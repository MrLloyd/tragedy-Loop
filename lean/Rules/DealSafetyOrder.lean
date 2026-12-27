import Rules.DealSafetyInstalled
namespace Rule.Deal.Evidence
open Casting Rule.Space Rule.Space.Safety Rule.Space.Cost Machine

def Rotation (s : Snapshot) (lib : Library) (a b c : String) :=
  (["J",a,b,c].Nodup ∧ ["J",a,b,c] ⊆ players) ∧
  eval lib s [("偏移",.n 0)] rotate = .ok (.key "席" a) ∧
  eval lib s [("偏移",.n 1)] rotate = .ok (.key "席" b) ∧
  eval lib s [("偏移",.n 2)] rotate = .ok (.key "席" c)

theorem rotate_all {lib : Library} {s : Snapshot} {initial : String}
    (start : ∀ env, eval lib s env (Casting.get (f "leader") (seat "0")) = .ok (.key "席" initial)) :
    ∃ a b c, Rotation s lib a b c := by
  unfold Casting.get seat E.key at start
  by_cases h : initial = "0"
  · refine ⟨"0","1","2",by decide,?_,?_,?_⟩
    all_goals
      simp [rotate,Casting.get,E.eq,E.n,E.key,klist,seat,v,eval.eq_1,eval.eq_2,eval.eq_5,
        eval.eq_6,start,h,List.lookup_cons,need,Bind.bind,Except.bind,Pure.pure,Except.pure,
        Binary.apply]
  · by_cases g : initial = "1"
    · refine ⟨"1","2","0",by decide,?_,?_,?_⟩
      all_goals
        simp [rotate,Casting.get,E.eq,E.n,E.key,klist,seat,v,eval.eq_1,eval.eq_2,eval.eq_5,
          eval.eq_6,start,g,List.lookup_cons,need,Bind.bind,Except.bind,Pure.pure,Except.pure,
          Binary.apply]
    · refine ⟨"2","0","1",by decide,?_,?_,?_⟩
      all_goals
        simp [rotate,Casting.get,E.eq,E.n,E.key,klist,seat,v,eval.eq_1,eval.eq_2,eval.eq_5,
          eval.eq_6,start,h,g,List.lookup_cons,need,Bind.bind,Except.bind,Pure.pure,Except.pure,
          Binary.apply]

def PointOwner (s : State) (e : E) (p : String) :=
  ∀ env, eval Round.program.library (restrict Round.program.schema 20 (snapshot s)) env e =
    .ok (.key "席" p)

theorem actual_order {s} (verified : verify Round.program = .ok ())
    (full : Complete Round.program.schema (snapshot s)) :
    ∃ a b c, ["J",a,b,c].Nodup ∧ ["J",a,b,c] ⊆ players ∧
      PointOwner s (seat "J") "J" ∧ PointOwner s Round.leader a ∧
      PointOwner s (.call "G5.轮值" (.n 1)) b ∧ PointOwner s (.call "G5.轮值" (.n 2)) c := by
  have declared : grant Round.program.schema 20 .now "leader" = some (.opt seatT) := by decide +kernel
  obtain ⟨v,read,t⟩ := complete_reads full _ _ _ _ declared
  obtain ⟨d,rest,hit,key,body⟩ := installed (d :=
    ⟨"G5.轮值","偏移",.nat,seatT,rotate⟩) verified (.inr (.inr (List.mem_iff_getElem?.mpr ⟨3,rfl⟩)))
  let snap := restrict Round.program.schema 20 (snapshot s)
  obtain ⟨initial,start⟩ : ∃ initial, ∀ env, eval rest snap env (Casting.get (f "leader") (seat "0")) =
      .ok (.key "席" initial) := by
    rcases typed_opt t with rfl|⟨u,rfl,ok⟩
    · refine ⟨"0",?_⟩
      intro env
      rw [Casting.get,eval.eq_5,f,eval.eq_3,read,seat,E.key,eval.eq_1]
      rfl
    · obtain ⟨p,rfl⟩ := typed_key ok
      refine ⟨p,?_⟩
      intro env
      rw [Casting.get,eval.eq_5,f,eval.eq_3,read,seat,E.key,eval.eq_1]
      rfl
  obtain ⟨a,b,c,⟨nd,subset⟩,first,second,third⟩ := rotate_all start
  have atTurn : ∀ i who, eval rest snap [("偏移",.n i)] rotate = .ok (.key "席" who) →
      PointOwner s (.call "G5.轮值" (.n i)) who := by
    intro i who ok env
    change locate "G5.轮值" Round.program.library = some (d,rest) at hit
    change d.arg = "偏移" at key
    change d.body = rotate at body
    rw [eval.eq_9,E.n,eval.eq_1,hit]
    simp only [Pure.pure,Except.pure,Bind.bind,Except.bind,key,body]
    exact ok
  refine ⟨a,b,c,nd,subset,?_,atTurn 0 _ first,atTurn 1 _ second,atTurn 2 _ third⟩
  intro env
  rw [seat,E.key,eval.eq_1]
  rfl

end Rule.Deal.Evidence
