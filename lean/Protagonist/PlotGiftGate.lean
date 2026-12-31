import Protagonist.PlotGift

/-! 将第五阶段的授权传到实际发动帧，区分回应清空与接受。
    友好加密只在媒体人②分支可能改动版图，FS 此处不能发动该项。 -/
namespace Joint.Plot
open Rule Rule.Casting Rule.Deal Rule.Deal.Evidence Rule.Space Rule.Space.Cost
  Rule.Space.Safety Rule.Machine Rule.Progress Rule.Ledger.Power Rule.Round Rule.Event.Evidence
  Rule.Friendly Rule.Friendly.Evidence.Gift
set_option maxRecDepth 24000
set_option maxHeartbeats 2200000

def SafeGift (s : State) := Valid s (fun u => ∃ key data, u = .pair key data ∧ SupportedGift key)

theorem safe_pending {s : State} (active : ActiveGift s.now) : SafeGift s := by
  obtain ⟨key,data,atKey,known⟩ := active
  intro u read
  rw [atKey] at read
  cases read
  exact ⟨_,_,rfl,known⟩

theorem active_code {lib snap env u}
    (run : eval lib snap env active.first = .ok u) :
    u = .pair (.key "卡" "") (.n 0) ∨
    ∃ payload, snap.now.lookup "activeUse" = some (.just (.pair u payload)) := by
  rw [E.first,eval.eq_4] at run
  obtain ⟨p,code,first⟩ := ok_bind run
  cases p <;> try contradiction
  cases first
  rw [active,Casting.get,eval.eq_5] at code
  obtain ⟨v,read,after⟩ := ok_bind code
  rw [f,eval.eq_3,readAt] at read
  have seen := need_hit read
  obtain ⟨a,initial,out⟩ := ok_bind after
  cases v <;> try contradiction
  · cases out
    obtain ⟨_,_,key,_,eq⟩ := Agree.pair_run (show eval _ _ _ (E.pair
      ((card "").pair (.n 0)) ((area "").pair ((txt "").pair args0))) = _ from initial)
    cases eq
    rw [E.pair,eval.eq_5,card,E.key,eval.eq_1,E.n,eval.eq_1] at key
    cases key
    exact .inl rfl
  · cases out
    exact .inr ⟨_,seen⟩

theorem not_explicit {lib snap env s name i} (safe : SafeGift s)
    (same : snap.now.lookup "activeUse" = s.now.lookup "activeUse")
    (no : name ∉ ["医生","上位存在",""]) :
    eval lib snap env (explicit name i) ≠ .ok (.b true) := by
  intro yes
  obtain ⟨u,code,right⟩ := equal_values yes
  rw [byKey,E.pair,eval.eq_5,card,E.key,eval.eq_1,E.n,eval.eq_1] at right
  cases right
  simp only [List.mem_cons,List.not_mem_nil,or_false] at no
  rcases active_code code with default | ⟨data,read⟩
  · cases default; exact no (.inr (.inr rfl))
  obtain ⟨_,_,eq,supported⟩ := safe _ (same.symm.trans read)
  cases eq
  rcases supported with doc|sup
  · cases doc;exact no (.inl rfl)
  · cases sup;exact no (.inr (.inl rfl))

theorem nonBoard_gift {lib snap env s z plus} (safe : SafeGift s)
    (same : snap.now.lookup "activeUse" = s.now.lookup "activeUse")
    (ok : z ∈ boardNames) (issue : eval lib snap env gains = .ok plus) : ¬ Adds z plus := by
  intro add
  unfold gains firstOf at issue
  simp only [List.foldr] at issue
  rcases or_cond issue with ⟨_,a⟩ | ⟨_,next⟩
  · exact not_card ok (adds_at add a)
  rcases or_cond next with ⟨_,a⟩ | ⟨_,next⟩
  · exact not_card ok (adds_at add a)
  rcases or_cond next with ⟨_,a⟩ | ⟨_,next⟩
  · exact not_card ok (adds_at add a)
  rcases or_cond next with ⟨_,a⟩ | ⟨_,next⟩
  · exact not_card ok (adds_at add a)
  rcases or_cond next with ⟨media,_⟩ | ⟨_,next⟩
  · exact not_explicit safe same (by decide) media
  rcases or_cond next with ⟨_,a⟩ | ⟨_,next⟩
  · exact not_card ok (adds_at add a)
  rcases or_cond next with ⟨_,a⟩ | ⟨_,next⟩
  · exact not_card ok (adds_at add a)
  rcases or_cond next with ⟨_,a⟩ | ⟨_,empty⟩
  · exact not_card ok (adds_at add a)
  · exact void empty add.choose_spec

end Joint.Plot
