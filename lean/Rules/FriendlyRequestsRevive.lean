import Rules.FriendlyRequestsCorpse

namespace Rule.Ledger.Friend
open Space Safety Cost Machine Casting Round Deal Deal.Evidence Friendly Friendly.Evidence Friendly.Evidence.Gift
open Rule.Progress (Transit transit stableField singleWrite same_pc unit_call after state_read)
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000


def reviveAdd (term : E) :=
  E.cond (both (explicit "仙人") (no (isVirtual term)))
    (Stock.value (fromCard (asCard term)) (token "友") (Casting.get (ex "limit") (.n 0))) Stock.noCounts

def rightName (snap : Snapshot) (env : Row) (term : E) :=
  eval program.library snap env (explicit "仙人") = .ok (.b true) →
    ∃ a, eval program.library snap env term = .ok (word a) ∧
      (V.key "卡" a ∈ Invariant.entities snap.now ∨ word a ∈ fakeRows.map Invariant.key)

theorem revival {snap env term ys}
    (scope : Scope snap.now) (roster : Roster snap)
    (ok : rightName snap env term)
    (free : SameBatch.avoids "卡名" term && SameBatch.avoids "解.卡名" term)
    (fixed : independent "卡注入" (asCard term))
    (add : eval program.library snap env (reviveAdd term) = .ok (cells ys)) :
    Certified snap.now (cells ys) := by
  rcases Progress.or_cond add with ⟨yes,body⟩|⟨_,no⟩
  · obtain ⟨hermit,actual⟩ := and_yes yes
    obtain ⟨a,evalA,position⟩ := ok hermit
    have here := real_name evalA position actual
    have link : ListLink program.library := ⟨⟨_,_,rfl,rfl,rfl⟩,⟨_,_,rfl,rfl,rfl⟩⟩
    have pos := decoded_place link roster scope free fixed evalA here
    intro x hx
    obtain ⟨_,_,p,_,rfl⟩ := Agree.pair_run (Agree.one_run body hx)
    obtain ⟨_,_,place,name,rfl⟩ := Agree.pair_run p
    rw [pos] at place
    cases place
    rw [token,E.key,eval.eq_1] at name
    cases name
    rintro _ _ eq _ _ h
    cases eq;cases h
    exact ⟨.inl (site_member here),rfl⟩
  · rw [Stock.noCounts,E.empty,eval.eq_1] at no
    rw [← Except.ok.inj no]
    exact empty_lines

def revivalAddress (n : Node) :=
  stableField n "roster" &&
    ((n.point == 202 && sameE n.guard (both (no (explicit "异界人")) (explicit "异界人" 2)) &&
      singleWrite n "adds" (reviveAdd returnName)) ||
     (n.point == 211 && sameE n.guard (both (no (empty atEnd)) (no needNew)) &&
      singleWrite n "adds" (reviveAdd returnName)) ||
     (n.point == 211 && singleWrite n "adds" (reviveAdd (treeArg 0))))

theorem reissued {snap x out}
    (scope : Scope snap.now)
    (ev : eval program.library snap [] (asLabels "复活" (singletonArgs atEnd)) = .ok out)
    (mem : Has x out) :
    rightName snap [("输入",x)] (treeArg 0) := by
  intro _
  obtain ⟨_,_,dead,issued,tag⟩ := switch_target ev mem
  obtain ⟨a,rfl,legal⟩ := in_corpse scope dead issued
  exact ⟨a,tag a rfl,legal⟩

theorem retained {snap env} (scope : Scope snap.now)
    (old : eval program.library snap [] (both (no (empty atEnd)) (no needNew)) = .ok (.b true)) :
    rightName snap env returnName := by
  intro hermit
  rw [constant_explicit (alt := [])] at hermit
  obtain ⟨_,_,dead,issued,tag⟩ := same_target hermit old
  obtain ⟨a,rfl,legal⟩ := in_corpse scope dead issued
  refine ⟨a,?_,legal⟩
  simpa only [returnName,explicit,hasKey,byKey,E.eq,E.first,E.second,active,emptyUse,Casting.get,card,E.pair,E.n,
    area,txt,E.key,f,eval.eq_5,eval.eq_4,eval.eq_3,eval.eq_1,eval.eq_6,args0,E.empty,
    Friendly.later,param,argAt,params,nth] using tag

theorem alien {snap env}
    (old : eval program.library snap [] (both (no (explicit "异界人")) (explicit "异界人" 2)) = .ok (.b true)) :
    rightName snap env returnName := by
  intro hermit
  rw [constant_explicit (alt := [])] at hermit
  have same := (explicit_eq hermit).symm.trans (explicit_eq (and_yes old).2)
  simp at same


end Rule.Ledger.Friend
