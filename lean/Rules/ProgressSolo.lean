import Rules.ProgressDuel
namespace Rule.Progress
open Casting Deal Deal.Evidence Rule.Space Rule.Space.Cost Rule.Space.Safety Machine

def roleTest :=
  let r := v "席与号"
  every [moduleIs "LL",no (empty Finale.locked),no (Finale.locked.has r.first),
    (Finale.letterOf r).eq (txt "C")]

theorem role_ready {s xs p i u}
    (moduleLL : ModuleLL s.now)
    (letters : s.now.lookup "letters" = some (Texts xs))
    (label : xs[i]?.getD "" = "C") (held : s.now.lookup "eligible" = some u)
    (present : ∃ q, Has (.key "席" q) u) (absent : ¬Has (.key "席" p) u)
    (lib : Library) (env : Row) :
    eval lib s (("席与号",atSeat p i)::env) roleTest = .ok (.b true) := by
  let row := ("席与号",atSeat p i)::env
  have card : eval lib s row (v "席与号") = .ok (atSeat p i) := by rw [v,eval.eq_2]; rfl
  have letter := letter_of card letters
  rw [label] at letter
  have a : eval lib s row (moduleIs "LL") = .ok (.b true) := by
    simp [moduleIs,E.eq,E.key,eval.eq_1,eval.eq_5,field_now moduleLL,Bind.bind,Except.bind,Binary.apply,
      Pure.pure,Except.pure]
  have b : eval lib s row (no (empty Finale.locked)) = .ok (.b true) := by
    obtain ⟨_,k,t,ys,rfl,m⟩ := present
    cases ys
    · contradiction
    · simp [no,empty,Finale.locked,E.size,E.eq,E.n,eval.eq_1,eval.eq_4,eval.eq_5,field_now held,
        Bind.bind,Except.bind,Binary.apply,Unary.apply,Pure.pure,Except.pure]
  have c : eval lib s row (no (Finale.locked.has (v "席与号").first)) = .ok (.b true) := by
    obtain ⟨_,k,t,ys,rfl,_⟩ := present
    have noC : V.key "席" p ∉ ys := fun seen => absent ⟨k,t,ys,rfl,seen⟩
    simp [no,Finale.locked,E.has,E.first,eval.eq_4,eval.eq_5,card,field_now held,
        Bind.bind,Except.bind,Binary.apply,Unary.apply,Pure.pure,Except.pure,atSeat,noC]
  have d : eval lib s row ((Finale.letterOf (v "席与号")).eq (txt "C")) = .ok (.b true) := by
    simp [E.eq,txt,E.key,eval.eq_1,eval.eq_5,letter,Bind.bind,Except.bind,Binary.apply,
      Pure.pure,Except.pure]
  change eval lib s row roleTest = _
  simp only [roleTest,every,List.foldr_cons,List.foldr_nil,both,
    Death.eval_cond a,Death.eval_cond b,Death.eval_cond c,Death.eval_cond d,if_true]
  rw [E.b,eval.eq_1]; rfl

theorem sole_positive {s xs p i u}
    (moduleLL : ModuleLL s.now)
    (letters : s.now.lookup "letters" = some (Texts xs))
    (id : (p,i) ∈ index) (label : xs[i]?.getD "" = "C") (held : s.now.lookup "eligible" = some u)
    (present : ∃ q, Has (.key "席" q) u) (absent : ¬Has (.key "席" p) u)
    (lib : Library) (env : Row) (t : Ty) :
    eval lib s env Finale.sole ≠ .ok (.many .seq t []) := by
  unfold Finale.sole fieldsOf
  apply positive_collection
  intro a run
  obtain ⟨_,_,_,src,eq,forward,_⟩ := flat_trace run
  rw [Finale.indexed,eval.eq_1] at src
  cases src
  cases eq
  have key : atSeat p i ∈ indexRows := List.mem_map.mpr ⟨(p,i),id,rfl⟩
  obtain ⟨vs,⟨prev,k,t',step⟩,sub⟩ := forward _ key
  have ready := role_ready moduleLL letters label held present absent lib
    (("累计." ++ "席与号",prev)::env)
  unfold roleTest at ready
  rw [Death.eval_cond ready,if_pos rfl] at step
  simp [E.one,v,eval.eq_2,eval.eq_4,List.lookup_cons,need,Bind.bind,Except.bind,Unary.apply] at step
  rw [← step.2.2] at sub
  exact List.not_mem_nil (sub (List.mem_singleton_self _))

theorem deduct_ll {s} (good : GoodLetters s) (who : Deducer s) : ModuleLL s.now := by
  obtain ⟨xs,_,_,_,hit,_,letter,_⟩ := who
  obtain ⟨_,known,_,ok⟩ := good.2
  rw [hit] at known
  have same := (V.many.inj (Option.some.inj known)).2.2
  apply ok
  intro h
  rw [h,List.map_nil,List.map_eq_nil_iff] at same
  subst xs
  simp at letter

def alphabetLib := after Round.program.library "LL.推理字母表"

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
theorem solo_links :
    Linked Round.program.library "LL.C席" "_单位" Finale.sole ∧
    Linked Round.program.library "LL.推理宽度" "_单位" calendar.size ∧
    Linked Round.program.library "LL.推理字母表" "_单位" names ∧
    Linked alphabetLib "F1.A" "_单位" (collect "制作卡" roster cardT (v "制作卡").first) :=
  ⟨⟨_,_,rfl,rfl,rfl⟩,⟨_,_,rfl,rfl,rfl⟩,⟨_,_,rfl,rfl,rfl⟩,⟨_,_,rfl,rfl,rfl⟩⟩

theorem who_ready {s} (ll : ModuleLL s.now) (deduces : Deducer s) (active : Claim s) :
    Positive Round.program.library (view 93 s) (expr "LL.C席") := by
  obtain ⟨xs,p,i,u,h,id,label,entitled,lacks⟩ := deduces
  obtain ⟨old,q,seen,member⟩ := active
  rw [entitled] at seen
  cases seen
  have m : grant Round.program.schema 93 .now "m" = some scopeT := by decide +kernel
  have l : grant Round.program.schema 93 .now "letters" = some Finale.lettersT := by decide +kernel
  have e : grant Round.program.schema 93 .now "eligible" = some Finale.ownersT := by decide +kernel
  intro t run
  rw [unit_call solo_links.1] at run
  exact sole_positive ((window m).trans ll) ((window l).trans h) id label ((window e).trans entitled)
    ⟨q,member⟩ lacks _ _ _ run

theorem word_support {c first s} (init : Flow.beginGame Round.program Round.extra c = .ok first)
    (reachable : Reach Round.program first s) (ll : ModuleLL s.now) :
    eval Round.program.library (view 93 s) [] (expr "LL.推理宽度") = .ok (.n 0) ∨
    Positive Round.program.library (view 93 s) (expr "LL.推理字母表") := by
  have full := (Invariant.reachable_layout init reachable).1
  have d : grant Round.program.schema 93 .now "calendar" = some (seqT dayT) := by decide +kernel
  have f : grant Round.program.schema 93 .now "roster" = some (seqT castT) := by decide +kernel
  obtain ⟨_,hd,typed⟩ := state_read full d
  obtain ⟨ds,rfl,_⟩ := typed_many typed
  cases ds with
  | nil =>
    left
    rw [unit_call solo_links.2.1,E.size,eval.eq_4,calendar,
      field_now ((window d).trans hd)]
    rfl
  | cons day ds =>
    right
    obtain ⟨r,legal,valid⟩ := parsed init
    have title := immutable_view (k := "m") (t := scopeT) init legal reachable (by decide) (by decide)
    have dates := immutable_view (k := "calendar") (t := seqT dayT) init legal reachable (by decide) (by decide)
    have namesAt := immutable_view (k := "roster") (t := seqT castT) init legal reachable (by decide) (by decide)
    obtain ⟨_,_,cards,existsCard⟩ := calendar_roster valid (title.trans ll) (dates.trans hd)
    intro t
    rw [unit_call solo_links.2.2.1]
    change eval alphabetLib (view 93 s) _ (expr "F1.A") ≠ _
    rw [unit_call solo_links.2.2.2]
    apply positive_collection
    intro u h
    rw [roster,field_now ((window f).trans (namesAt.symm.trans cards))] at h
    cases h
    contradiction

theorem usable_code {p s n who x count} (shape : n.offer = .words who count x)
    (people : Positive p.library (restrict p.schema n.point (snapshot s)) who)
    (support : eval p.library (restrict p.schema n.point (snapshot s)) [] count = .ok (.n 0) ∨
      Positive p.library (restrict p.schema n.point (snapshot s)) x) : Usable p s n := by
  rcases support with zero|pos
  · intro m d b h
    rw [shape,bindOffer] at h
    obtain ⟨a,whoValue,k⟩ := ok_bind h
    obtain ⟨group,groupValue,k⟩ := ok_bind k
    obtain ⟨_,value,k⟩ := ok_bind k
    rw [zero] at value
    cases value
    obtain ⟨_,_,k⟩ := ok_bind k
    split at k <;> try contradiction
    cases k
    exact ⟨fun h => nonempty_people people whoValue groupValue (Mode.pick.inj h),
      by simp [Domain.card]⟩
  · exact usable_words shape people pos

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
theorem reasoning_progress {c first s} (verified : verify Round.program = .ok ())
    (init : Flow.beginGame Round.program Round.extra c = .ok first)
    (reachable : Reach Round.program first s) (pc : s.pc = pcAt "整组推理") :
    Safety.Progress Round.program s := by
  have full := (Invariant.reachable_layout init reachable).1
  obtain ⟨present,who⟩ := locked_reach init reachable _ pc (by decide)
  have ded := who rfl
  have ll := deduct_ll (reachable_letters init reachable) ded
  have only : rows "整组推理" = [row "整组推理" 0] := rfl
  apply by_node verified full pc (decided_single only rfl)
  · intro m eq on
    have member := listed eq on
    rw [only,List.mem_singleton] at member
    subst m
    exact usable_code (who := expr "LL.C席") (x := expr "LL.推理字母表") (count := expr "LL.推理宽度")
      rfl (who_ready ll ded present) (word_support init reachable ll)
  · intro m eq on
    have member := listed eq on
    rw [only,List.mem_singleton] at member
    subst m
    exact connect_winner (w := Flow.deduction) (a := .unit ⟨"决战准备",[]⟩) verified full on.1 rfl

end Rule.Progress
