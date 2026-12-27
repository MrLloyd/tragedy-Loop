import Inverse.RecoverPlanOutside

/-! LL.R9 检查制作名单上的单面密钥。普通卡由实装的槽袋相等反读，
    局外人读其直接获配值，模仿犯在制作表的身份栏为空。 -/
namespace Inverse.RecoverPlan
open Rule Casting Rule.Progress Rule.Space.Cost Rule.Space.Safety Rule.Deal.Evidence CastingPlan

set_option maxRecDepth 9000
set_option maxHeartbeats 1100000

variable {r : Row} {raw cards : List V} {m : String} {ns : List String} {p : Plan}

private def keyFace : V := .pair (.key "身份" "密钥") (.null roleT)
private def baseFace : V := .pair (.key "身份" "平民") (.null roleT)
private def face : V → V
  | .pair _ (.pair (.just a) _) => a
  | _ => baseFace
private def keyTest := (castFace (v "配角")).eq (.un .just (single (role "密钥")))
private def isKey (row : V) := face row == keyFace

private theorem sees_face {row prev} (typed : Typed row castT) :
    eval allocLib (validView r) (cardEnv raw row prev) assignedFace = .ok (face row) := by
  obtain ⟨_,_,rfl,_,body⟩ := typed_pair typed
  obtain ⟨_,_,rfl,tag,_⟩ := typed_pair body
  rcases typed_opt tag with rfl|⟨_,rfl,_⟩ <;>
    simp only [assignedFace,faceOf,Casting.get,castFace,assignedCard,v,E.first,E.second,
      common,Casting.single,E.pair,role,E.key,eval.eq_1,eval.eq_2,eval.eq_4,eval.eq_5,
      cardEnv,List.lookup_cons,beq_self_eq_true,need,Bind.bind,Except.bind,Unary.apply,
      Binary.apply,Pure.pure,Except.pure] <;> rfl

private theorem test_row {row prev} (typed : Typed row castT) :
    eval paramLib (validView r) (("配角",row)::("累计.配角",prev)::locals) keyTest =
      .ok (.b (isKey row)) := by
  obtain ⟨_,_,rfl,_,body⟩ := typed_pair typed
  obtain ⟨_,_,rfl,tag,_⟩ := typed_pair body
  rcases typed_opt tag with rfl|⟨_,rfl,_⟩ <;>
    simp [keyTest,E.eq,castFace,v,E.first,E.second,Casting.single,E.pair,role,E.key,
      eval.eq_1,eval.eq_2,eval.eq_4,eval.eq_5,List.lookup_cons,need,Bind.bind,Except.bind,
      Unary.apply,Binary.apply,Pure.pure,Except.pure,isKey,face,baseFace,keyFace]
  all_goals rw [Bool.eq_iff_iff]; simp

private theorem scan (good : Elements cards castT) (start : Bool) :
    cards.foldlM (fun z x => eval paramLib (validView r)
      (("配角",x)::("累计.配角",z)::locals) (either (acc "配角") keyTest))
      (.b start) = .ok (.b (start || cards.any isKey)) := by
  induction cards generalizing start with
  | nil => simp [List.foldlM]; rfl
  | cons row rows ih =>
    have step : eval paramLib (validView r) (("配角",row)::("累计.配角",.b start)::locals)
        (either (acc "配角") keyTest) = .ok (.b (start || isKey row)) := by
      have prior : eval paramLib (validView r) (("配角",row)::("累计.配角",.b start)::locals)
          (acc "配角") = .ok (.b start) := read_acc (name := "配角")
      cases start
      · rw [either,Death.eval_cond prior,if_neg (by decide)]
        exact test_row (good _ List.mem_cons_self)
      · rw [either,Death.eval_cond prior,if_pos rfl,E.b,eval.eq_1];rfl
    rw [List.foldlM_cons,step]
    simpa only [List.any_cons,Bool.or_assoc] using
      ih (fun _ h => good _ (List.mem_cons_of_mem _ h)) (start || isKey row)

private theorem roster_key (valid : Valid r) (plan : FromRow r m p)
    (read : r.lookup "roster" = some (.many .seq castT cards)) (ll : "LL.R9" ∈ p.x) :
    (∃ row ∈ cards, face row = keyFace) ↔ p.added = none := by
  obtain ⟨y,x,b,a,z,rs,ids,given,ss,h,t,rfl⟩ := plan
  obtain ⟨view,good⟩ := legal_roster valid read
  have seen : eval paramLib (validView r) locals (anyOf "配角" roster keyTest) =
      .ok (.b (cards.any isKey)) := by
    rw [anyOf,eval.eq_8,roster,field_now view,E.b,eval.eq_1]
    exact scan good false
  have req := required (k := "added") (e := needsAdded) valid
    (List.mem_iff_getElem?.mpr ⟨7,rfl⟩) h.addition
  have on := owns_eq h "LL.R9"
  rw [List.contains_iff_mem.mpr (show "LL.R9" ∈ x from ll)] at on
  unfold keyTest at seen
  rw [needsAdded,both,Death.eval_cond on,if_pos rfl,no,eval.eq_4,seen] at req
  change Except.ok (V.b (!cards.any isKey)) = Except.ok (V.b a.isSome) at req
  change _ ↔ a = none
  have eq := V.b.inj (Except.ok.inj req)
  have test : cards.any isKey = true ↔ a = none := by
    cases a <;> cases hh : cards.any isKey <;> simp [hh] at eq ⊢
  simpa [List.any_eq_true,isKey] using test

private def RawKey (u : V) := ∃ src, u = .pair keyFace src

private theorem decoded_key {u : V} {s : Slot} (good : Typed u slotT) (ok : readSlot u = .ok s) :
    (s.front = "密钥" ∧ s.back = none) ↔ RawKey u := by
  obtain ⟨_,_,rfl,ft,st⟩ := typed_pair good
  obtain ⟨_,_,rfl,front,back⟩ := typed_pair ft
  obtain ⟨k,rfl⟩ := typed_key front
  obtain ⟨ss,rfl,_⟩ := typed_many st
  rcases typed_opt back with rfl|⟨_,rfl,t⟩
  · simp only [readSlot,pure_bind] at ok
    obtain ⟨src,_,eq⟩ := ok_bind ok
    cases eq
    simp [RawKey,keyFace]
  · obtain ⟨_,rfl⟩ := typed_key t
    simp only [readSlot,pure_bind] at ok
    obtain ⟨src,_,eq⟩ := ok_bind ok
    cases eq
    simp [RawKey,keyFace]

private theorem key_perm {ss : List Slot} (good : Elements raw slotT)
    (ok : raw.mapM readSlot = .ok ss) :
    (∃ s ∈ ss, s.front = "密钥" ∧ s.back = none) ↔ ∃ u ∈ raw, RawKey u := by
  rw [← decoded_slots ok]
  constructor
  · rintro ⟨s,mem,h⟩
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp mem
    obtain ⟨v,_,ev⟩ := decode_mem ok hu
    have eq : decodeSlot u = v := by rw [decodeSlot,ev];rfl
    exact ⟨u,hu,(decoded_key (good _ hu) ev).mp (eq ▸ h)⟩
  · rintro ⟨u,hu,hk⟩
    obtain ⟨v,_,ev⟩ := decode_mem ok hu
    have eq : decodeSlot u = v := by rw [decodeSlot,ev];rfl
    exact ⟨v,List.mem_map.mpr ⟨u,hu,eq⟩,(decoded_key (good _ hu) ev).mpr hk⟩

private theorem emits_key {row vs} (ty : Typed row castT)
    (emit : Produced allocLib (validView r) (allocEnv raw) "分配卡" takeSlot row vs) :
    (∃ q ∈ vs, RawKey q) ↔ standard (cardName row) = true ∧ face row = keyFace := by
  obtain ⟨prev,k,t,step⟩ := emit
  change eval allocLib (validView r) (cardEnv raw row prev) takeSlot = _ at step
  obtain ⟨on,flag⟩ := cond_bit step
  unfold takeSlot at step
  rw [Death.eval_cond flag] at step
  have ef := sees_face (raw := raw) (r := r) (prev := prev) ty
  cases on with
  | false =>
    rw [if_neg (by decide),E.empty,eval.eq_1] at step
    cases step
    simp only [List.not_mem_nil,false_and,exists_false,false_iff]
    rintro ⟨ha,hf⟩
    rw [hf] at ef
    rw [normalCard,both,Death.eval_cond (is_standard ty r raw prev),ha,if_pos rfl,
      neg,no,eval.eq_4,E.eq,eval.eq_5,ef] at flag
    simp [common,Casting.single,E.pair,role,E.key,eval.eq_1,eval.eq_5,Unary.apply,
      Binary.apply,keyFace,Bind.bind,Except.bind,Pure.pure,Except.pure] at flag
  | true =>
    have hs := (checked_both flag).1
    rw [is_standard ty r raw prev] at hs
    have active := V.b.inj (Except.ok.inj hs)
    rw [if_pos rfl,E.one,eval.eq_4] at step
    obtain ⟨_,pair,one⟩ := ok_bind step
    rw [E.pair,eval.eq_5,ef] at pair
    obtain ⟨_,pre,next⟩ := ok_bind pair
    cases pre
    obtain ⟨_,_,eq⟩ := ok_bind next
    cases eq
    cases one
    simp [RawKey,active]

private theorem ordinary_key {ss : List Slot} (valid : Valid r)
    (read : r.lookup "roster" = some (.many .seq castT cards))
    (t : Decoded r slots slotT readSlot ss) :
    (∃ s ∈ ss, s.front = "密钥" ∧ s.back = none) ↔
      ∃ row ∈ cards, standard (cardName row) = true ∧ face row = keyFace := by
  obtain ⟨view,good⟩ := legal_roster valid read
  obtain ⟨raw,ev,typed,decode⟩ := allocation_slots t
  obtain ⟨vs,run,perm⟩ := filled_permutation valid ev
  obtain ⟨_,_,_,input,eq,fwd,bwd⟩ := flat_trace run
  rw [roster,field_now view] at input
  cases input
  cases eq
  rw [key_perm typed decode]
  constructor
  · rintro ⟨q,mem,h⟩
    obtain ⟨row,hr,piece,emit,has⟩ := bwd q (perm.mem_iff.mpr mem)
    exact ⟨row,hr,(emits_key (good _ hr) emit).mp ⟨q,has,h⟩⟩
  · rintro ⟨row,hr,h⟩
    obtain ⟨piece,emit,sub⟩ := fwd row hr
    obtain ⟨q,mem,hq⟩ := (emits_key (good _ hr) emit).mpr h
    exact ⟨q,perm.mem_iff.mp (sub mem),hq⟩


private theorem one_name {row row' : V} (nd : (cards.map cardName).Nodup)
    (left : row ∈ cards) (right : row' ∈ cards) (eq : cardName row = cardName row') :
    row = row' := by
  induction cards with
  | nil => contradiction
  | cons c cs ih =>
    obtain ⟨miss,tail⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp left with rfl|h <;> rcases List.mem_cons.mp right with rfl|g
    · rfl
    · exact False.elim (miss (List.mem_map.mpr ⟨_,g,eq.symm⟩))
    · exact False.elim (miss (List.mem_map.mpr ⟨_,h,eq⟩))
    · exact ih tail h g

private theorem not_mimic {row}
    (valid : Valid r) (read : r.lookup "roster" = some (.many .seq castT cards))
    (ev : eval allocLib (validView r) locals slots = .ok (.many .seq slotT raw))
    (mem : row ∈ cards) (mimic : cardName row = "模仿犯") : face row ≠ keyFace := by
  obtain ⟨_,tail,rfl,kt,body⟩ := typed_pair ((legal_roster valid read).2 row mem)
  obtain ⟨who,rfl⟩ := typed_key kt
  change who = "模仿犯" at mimic
  subst who
  have ok := allocation_each valid read ev _ mem
  have test := checked_each ok _ (List.mem_iff_getElem?.mpr ⟨1,rfl⟩)
  rw [Death.eval_cond (is_standard ((legal_roster valid read).2 _ mem) r raw (.b true)),
    if_neg (by simp [cardName,standard])] at test
  have on : eval allocLib (validView r)
      (cardEnv raw (.pair (.key "卡" "模仿犯") tail) (.b true))
      (assignedCard.first.eq (Casting.card "模仿犯")) = .ok (.b true) := by
    simp [assignedCard,v,E.first,eval.eq_2,eval.eq_4,cardEnv,List.lookup_cons,Rule.need,
      E.eq,Casting.card,E.key,eval.eq_1,eval.eq_5,Unary.apply,Binary.apply,Bind.bind,
      Except.bind,Pure.pure,Except.pure]
  rw [specialCheck,Death.eval_cond on,if_pos rfl] at test
  have empty := checked_each test _ (List.mem_iff_getElem?.mpr ⟨0,rfl⟩)
  obtain ⟨_,_,rfl,tag,_⟩ := typed_pair body
  rcases typed_opt tag with rfl|⟨_,rfl,_⟩
  · simp [face,baseFace,keyFace]
  · simp [no,present,castFace,assignedCard,v,E.first,E.second,eval.eq_2,eval.eq_4,
      cardEnv,List.lookup_cons,need,Unary.apply,Bind.bind,Except.bind] at empty

private theorem outside_iff {k} (valid : Valid r)
    (read : r.lookup "roster" = some (.many .seq castT cards))
    (out : OutsideRead r cards k) :
    ∃ row ∈ cards, cardName row = "局外人" ∧ (face row = keyFace ↔ k = "密钥") := by
  obtain ⟨row,mem,who,raw,ev,front,back⟩ := out
  have typed := (legal_roster valid read).2 row mem
  have ef := sees_face (raw := raw) (r := r) (prev := .b true) typed
  rw [E.first,eval.eq_4,ef] at front
  rw [no,eval.eq_4,present,eval.eq_4,E.second,eval.eq_4,ef] at back
  refine ⟨row,mem,who,?_⟩
  obtain ⟨_,_,rfl,_,body⟩ := typed_pair typed
  obtain ⟨_,_,rfl,tag,_⟩ := typed_pair body
  rcases typed_opt tag with rfl|⟨_,rfl,good⟩
  · simp [face,baseFace,Unary.apply,Bind.bind,Except.bind] at front
    simp [face,baseFace,keyFace,← front]
  · obtain ⟨_,_,rfl,tk,tb⟩ := typed_pair good
    obtain ⟨_,rfl⟩ := typed_key tk
    simp [face,Unary.apply,Bind.bind,Except.bind] at front
    rcases typed_opt tb with rfl|⟨_,rfl,_⟩
    · simp [face,keyFace,front]
    · simp [face,Unary.apply,Bind.bind,Except.bind] at back

/-- 只对原名单实际读出的局外人核验。无附加的菜单或选择先验。 -/
theorem final_key (valid : Valid r) (plan : FromRow r m p)
    (read : r.lookup "roster" = some (.many .seq castT cards))
    (order : (cards.map cardName).Perm ns) :
    ∀ o, (o = none ∧ "局外人" ∉ ns ∨ ∃ k, o = some k ∧ OutsideRead r cards k) →
    "LL.R9" ∈ p.x →
    (((∃ s ∈ p.slots, s.front = "密钥" ∧ s.back = none) ∨ o = some "密钥") ↔
      p.added = none) := by
  intro o matchOut ll
  rw [← roster_key valid plan read ll]
  have nd := legal_nodup valid read (List.Perm.refl _)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,t,rfl⟩ := plan
  obtain ⟨raw,ev,_,_⟩ := allocation_slots t.slotTable
  simp only [PlanCoverage.candidate,ordinary_key valid read t.slotTable]
  constructor
  · rintro (⟨row,mem,_,eq⟩|eq)
    · exact ⟨row,mem,eq⟩
    · subst o
      rcases matchOut with ⟨no,_⟩|⟨k,eq,hk⟩
      · contradiction
      · cases eq
        obtain ⟨row,mem,_,iff⟩ := outside_iff valid read hk
        exact ⟨row,mem,iff.mpr rfl⟩
  · rintro ⟨row,mem,h⟩
    have notCopy : cardName row ≠ "模仿犯" :=
      fun eq => not_mimic valid read ev mem eq h
    by_cases out : cardName row = "局外人"
    · rcases matchOut with ⟨_,miss⟩|⟨k,rfl,hk⟩
      · exact False.elim (miss (order.mem_iff.mp (List.mem_map.mpr ⟨row,mem,out⟩)))
      · obtain ⟨other,member,name,iff⟩ := outside_iff valid read hk
        have same := one_name nd mem member (out.trans name.symm)
        subst other
        exact .inr (congrArg some (iff.mp h))
    · exact .inl ⟨row,mem,by simp [standard,out,notCopy],h⟩


end Inverse.RecoverPlan
