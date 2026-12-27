import Rules.FriendlyRequestsBasic

namespace Rule.Ledger.Friend
open Space Safety Cost Machine Casting Round Deal Deal.Evidence Friendly Friendly.Evidence Friendly.Evidence.Gift
open Rule.Progress (Transit transit stableField singleWrite same_pc unit_call after state_read)
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000


theorem names_in {s lib env k items}
    (tag : eval lib s env active.first = .ok (holder k))
    (chosen : eval lib s env (Friendly.skill items) = .ok (.b true)) :
    k ∈ items := List.contains_iff_mem.mp
  (V.b.inj (Except.ok.inj ((matches_key tag items).symm.trans chosen)))

theorem friendly_item {s lib env k}
    (tag : eval lib s env active.first = .ok (holder k))
    (chosen : eval lib s env
      (someOf [exchanged,Friendly.skill [("教主",1),("大小姐",1),("偶像",2),("UP主",1)]]) =
      .ok (.b true)) : k ∈ recipients := by
  simp only [someOf,List.foldr_nil,List.foldr_cons] at chosen
  rcases Progress.or_cond chosen with ⟨yes,_⟩|⟨_,other⟩
  · rw [approval_key tag (and_yes yes).1];decide
  rcases Progress.or_cond other with ⟨yes,_⟩|⟨_,no⟩
  · exact (by decide : [("教主",1),("大小姐",1),("偶像",2),("UP主",1)] ⊆ recipients)
      (names_in tag yes)
  · rw [E.b,eval.eq_1] at no; cases no

theorem anxiety_item {s lib env k}
    (tag : eval lib s env active.first = .ok (holder k))
    (chosen : eval lib s env (either (explicit "媒体人") (both signed ((param 1).eq (txt "1")))) =
      .ok (.b true)) : k ∈ recipients := by
  rcases Progress.or_cond chosen with ⟨yes,_⟩|⟨_,other⟩
  · rw [approval_key tag yes];decide
  · exact (by decide : [("医生",1),("教师",1)] ⊆ recipients) (names_in tag (and_yes other).1)

theorem authorized_gains {s lib env k z post ps} {b : Pool}
    (roster : Roster s) (link : ListLink lib) (scope : Scope s.now)
    (read : s.now.lookup "tokens" = some (cells b.old))
    (stock : Good (Invariant.entityPlaces s.now) b.old)
    (use : eval lib s env active = .ok ((holder k).pair (V.pair z (.pair post ps))))
    (legal : Legal (Invariant.entities s.now) b.old k ps)
    (run : eval lib s env gains = .ok (cells b.plus))
    (spent : eval lib s env deductions = .ok (cells b.minus)) :
    Requests (Invariant.entityPlaces s.now) b := by
  have tag : eval lib s env active.first = .ok (holder k) := by rw [E.first,eval.eq_4,use];rfl
  have plainItem : ∀ n token, k ∈ recipients → plain (.key "种类" token) →
      eval lib s env (Stock.add victim token n) = .ok (cells b.plus) →
      Requests (Invariant.entityPlaces s.now) b :=
    fun _ _ h ok ev => certified_requests (ordinary roster link scope use (legal.1 h) ok ev)
  simp only [gains,firstOf,List.foldr_cons,List.foldr_nil] at run
  rcases Progress.or_cond run with ⟨yes,body⟩|⟨_,run⟩
  · exact plainItem 1 "友" (friendly_item tag yes) (by decide) body
  rcases Progress.or_cond run with ⟨yes,body⟩|⟨_,run⟩
  · exact plainItem 2 "友" (by rw [approval_key tag yes];decide) (by decide) body
  rcases Progress.or_cond run with ⟨yes,body⟩|⟨_,run⟩
  · exact plainItem 1 "不安" (anxiety_item tag yes) (by decide) body
  rcases Progress.or_cond run with ⟨yes,body⟩|⟨_,run⟩
  · exact plainItem 2 "不安" (by rw [approval_key tag yes];decide) (by decide) body
  rcases Progress.or_cond run with ⟨yes,body⟩|⟨_,run⟩
  · exact certified_requests (media_pos roster link scope use (legal.2.1 (approval_key tag yes)) body)
  rcases Progress.or_cond run with ⟨yes,body⟩|⟨_,run⟩
  · exact certified_requests (superior roster link scope use (legal.2.2.1 (approval_key tag yes)) body)
  rcases Progress.or_cond run with ⟨yes,body⟩|⟨_,run⟩
  · obtain ⟨police,free⟩ := and_yes yes
    exact place_guard roster link scope read stock use
      (legal.1 (by rw [approval_key tag police];decide)) free body
  rcases Progress.or_cond run with ⟨yes,body⟩|⟨_,none⟩
  · have eq := approval_key tag (and_yes yes).1
    subst k
    exact transfer roster link scope use (legal.2.2.2 rfl) yes body spent
  · rw [Stock.noCounts,E.empty,eval.eq_1] at none
    apply certified_requests (r := s.now)
    rw [← Except.ok.inj none]
    exact empty_lines

end Rule.Ledger.Friend
