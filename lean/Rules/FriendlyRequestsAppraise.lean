import Rules.FriendlyRequestsRecipient

namespace Rule.Ledger.Friend
open Space Safety Cost Machine Casting Round Deal Deal.Evidence Friendly Friendly.Evidence Friendly.Evidence.Gift
open Rule.Progress (Transit transit stableField singleWrite same_pc unit_call after state_read)
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000


def priced (a b : E) := collect "转筹" (presentTypes a) argsT
  (fields [text a,text b,text (v "转筹")])
def safe (name : String) (x : E) := SameBatch.avoids name x && SameBatch.avoids ("累计." ++ name) x

theorem keep {lib s env name e v} (free : safe name e) (ev : eval lib s env e = .ok v) (x y) :
    eval lib s ((name,x)::("累计." ++ name,y)::env) e = .ok v := by
  obtain ⟨h,i⟩ := Bool.and_eq_true_iff.mp free
  exact (SameBatch.omission lib s _ x _ e h []).trans
    ((SameBatch.omission lib s _ y _ e i []).trans ev)

def suitable (a : E) := safe "转筹" a && independent "点筹" ((fromCard a).pair (v "有此种")) &&
    independent "卡注入" a && safe "有此种" (fromCard a)

theorem appraised_item {lib s env left right a b xs out ps}
    (scope : Scope s.now) (read : s.now.lookup "tokens" = some (cells xs))
    (first : eval lib s env left = .ok (.key "卡" a)) (m : CardAt (Invariant.entities s.now) a)
    (second : eval lib s env right = .ok (.key "卡" b)) (n : CardAt (Invariant.entities s.now) b)
    (leftSafe : suitable left) (rightSafe : suitable right)
    (run : eval lib s env (priced left right) = .ok out) (seen : Has ps out) :
    Appraised (Invariant.entities s.now) xs ps := by
  simp only [suitable,Bool.and_eq_true] at leftSafe rightSafe
  obtain ⟨_,listed,eq⟩ := scope.crew.listed _ m
  cases eq
  rw [priced,collect] at run
  obtain ⟨_,_,_,_,source,known,term,hit⟩ := unpack run seen
  have pos := card_value leftSafe.1.2 first listed
  obtain ⟨k,kind,rfl,positive⟩ := present_moved leftSafe.1.1.2 (keep leftSafe.2 pos) read source known
  have tag := Agree.one_run term hit
  simp only [fields,List.foldr_cons,List.foldr_nil,E.cat,E.one,text,v,E.empty,
    eval.eq_2,eval.eq_1,eval.eq_4,eval.eq_5,keep leftSafe.1.1.1 first,keep rightSafe.1.1.1 second] at tag
  exact ⟨a,b,k,m,n,.inr ⟨kind,positive⟩,(Except.ok.inj tag).symm⟩

def numbered (name : String) := Casting.get (.bin .index others (v name)) (card "")

theorem numbered_value {lib s env count out t vs idx}
    (read : eval lib s env others = .ok (.many .seq t vs))
    (number : eval lib s env (v count) = .ok idx)
    (range : eval lib s env (.un .range others.size) = .ok out)
    (seen : Has idx out) :
    ∃ x ∈ vs, eval lib s env (numbered count) = .ok x := by
  rw [eval.eq_4,E.size,eval.eq_4,read] at range
  cases range
  obtain ⟨_,_,_,eq,m⟩ := seen
  cases eq
  obtain ⟨j,h,rfl⟩ := List.mem_map.mp m
  have bound := List.mem_range.mp h
  refine ⟨vs[j],List.getElem_mem bound,?_⟩
  simp [numbered,Casting.get,eval.eq_5,read,number,Bind.bind,Except.bind,Binary.apply,
    List.getElem?_eq_getElem bound,card,E.key,eval.eq_1,Pure.pure,Except.pure]

theorem appraisal_arg {lib s env xs t vs out ps}
    (scope : Scope s.now) (read : s.now.lookup "tokens" = some (cells xs))
    (othersHere : eval lib s env others = .ok (.many .seq t vs))
    (all : ∀ x ∈ vs, x ∈ Invariant.entities s.now)
    (run : eval lib s env (appraisal others) = .ok out) (seen : Has ps out) :
    Appraised (Invariant.entities s.now) xs ps := by
  rw [appraisal] at run
  obtain ⟨i,prev,_,_,rangeI,mI,item,hit⟩ := unpack run seen
  obtain ⟨j,next,_,_,rangeJ,mJ,body,inside⟩ := unpack item hit
  let ctx : Row := [("右序",j),("累计.右序",next),("左序",i),("累计.左序",prev)] ++ env
  have src : eval lib s ctx others = .ok (.many .seq t vs) :=
    keep (name := "右序") (by decide +kernel) (keep (name := "左序") (by decide +kernel) othersHere _ _) _ _
  have idx : eval lib s ctx (v "左序") = .ok i := by rw [v,eval.eq_2];rfl
  have jdx : eval lib s ctx (v "右序") = .ok j := by rw [v,eval.eq_2];rfl
  have rg : eval lib s ctx (.un .range others.size) = .ok _ :=
    keep (name := "右序") (by decide +kernel) rangeJ _ _
  obtain ⟨x,h,a⟩ := numbered_value src idx (keep (name := "右序") (by decide +kernel)
      (keep (name := "左序") (by decide +kernel) rangeI _ _) _ _) mI
  obtain ⟨y,g,b⟩ := numbered_value src jdx rg mJ
  have source := all x h
  have dest := all y g
  obtain ⟨who,_,rfl⟩ := scope.crew.listed _ source
  obtain ⟨whom,_,rfl⟩ := scope.crew.listed _ dest
  obtain ⟨_,step⟩ := yes_branch body inside
  rw [eval.eq_7] at step
  obtain ⟨u,opts,remaining⟩ := ok_bind step
  rcases Event.Bound.cond_result remaining with none|found
  · have tag := Agree.one_run none inside
    have fixedL := (SameBatch.omission lib s "可移" u _ (numbered "左序") (by decide +kernel) []).trans a
    have fixedR := (SameBatch.omission lib s "可移" u _ (numbered "右序") (by decide +kernel) []).trans b
    change eval lib s (("可移",u)::ctx) (numbered "左序") = _ at fixedL
    change eval lib s (("可移",u)::ctx) (numbered "右序") = _ at fixedR
    change eval lib s (("可移",u)::ctx) (fields [text (numbered "左序"),text (numbered "右序"),txt ""]) = _ at tag
    simp only [fields,List.foldr_cons,List.foldr_nil,E.cat,E.one,text,E.empty,txt,E.key,
      eval.eq_1,eval.eq_4,eval.eq_5,List.nil_append,fixedL,fixedR] at tag
    exact ⟨who,whom,"",source,dest,.inl rfl,(Except.ok.inj tag).symm⟩
  · rw [v,eval.eq_2] at found
    cases found
    rcases Agree.from_cat opts inside with ⟨_,left,valid⟩|⟨_,right,valid⟩
    · exact appraised_item scope read a source b dest (by decide +kernel) (by decide +kernel) left valid
    · exact appraised_item scope read b dest a source (by decide +kernel) (by decide +kernel) right valid

end Rule.Ledger.Friend
