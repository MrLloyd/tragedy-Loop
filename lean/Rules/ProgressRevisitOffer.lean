import Rules.ProgressRevisitFresh

namespace Rule.Friendly.Evidence.Gift
open Space Safety Cost Machine Casting Round Deal Deal.Evidence
open Rule.Progress (Transit Leg same_pc transit path_front stops nearby stableField)
set_option maxRecDepth 12000
set_option maxHeartbeats 1400000


theorem leader_player {s} (verified : verify program = .ok ())
    (full : Complete program.schema (snapshot s)) :
    ∃ p ∈ players, firstUser s = .key "席" p := by
  obtain ⟨a,b,c,_,sub,_,owner,_⟩ := actual_order verified full
  obtain ⟨v,index,localized⟩ := extracted leader_site (owner [])
  rw [E.n,eval.eq_1] at index
  cases index
  have eq : (atPoint s 200).now.lookup "leader" = (atPoint s 20).now.lookup "leader" :=
    (visible200 s (by decide)).trans
    (visible_lookup (show grant program.schema 20 .now "leader" = some (.opt Deal.seatT)
      by decide +kernel) s.now).symm
  exact ⟨a,sub (by simp),Except.ok.inj ((((leader_read (real_sample verified full)).1).symm.trans
    (rotate_agrees eq _)).trans localized)⟩

def Owner (s : State) (p : V) :=
  (s.now.lookup "phase" = some (.key "文本" "5") ∧ p = .key "席" "J") ∨
  (s.now.lookup "phase" = some (.key "文本" "6") ∧ p = firstUser s)

def Fresh (s : State) (p key : V) :=
  (p.pair key) ∈ possibleKeys ∧ available s.now (p.pair key) = true

def Granted (s m : State) := ∃ p key data, Owner s p ∧ Fresh s p key ∧
    m.now.lookup "activeUse" = some (.just (.pair key data))

theorem opportunity {s m : State} {snap : Snapshot} {p opt output label u}
    (verified : verify program = .ok ()) (full : Complete program.schema (snapshot s))
    (owner : Owner s p)
    (fixed : ∀ k ∈ ["loop","day","phase","friendUses"], snap.now.lookup k = s.now.lookup k)
    (run : eval offersLib snap [("使用者及内调",p.pair opt)] offered = .ok output)
    (seen : Has (.pair label u) output) (put : m.now.lookup "activeUse" = some (.just u)) :
    Granted s m := by
  obtain ⟨o⟩ := from_offer run seen
  obtain ⟨a,i,data,descr,small,legal⟩ := finite_offer run seen
  obtain ⟨name,listed,rfl⟩ := legal
  have eq := (V.pair.inj (o.value.symm.trans descr)).1
  rw [descr] at put
  refine ⟨p,_,data,owner,⟨?_,?_⟩,put⟩
  · obtain ⟨player,inside,rfl⟩ : ∃ name ∈ players, p = .key "席" name := by
      rcases owner with ⟨_,rfl⟩|⟨_,rfl⟩
      · exact ⟨"J",by decide,rfl⟩
      · exact leader_player verified full
    have sub : players ⊆ ["J","0","1","2"] := by decide
    have ix : i ∈ [0,1] := by simp; omega
    exact List.mem_flatMap.mpr ⟨player,sub inside,List.mem_flatMap.mpr
      ⟨name,listed,List.mem_map.mpr ⟨i,ix,rfl⟩⟩⟩
  · obtain ⟨_,rl,_⟩ := Rule.Progress.state_read (s := s) (key := "loop") (pt := 0)
      (t := .nat) full (by decide +kernel)
    obtain ⟨_,rd,_⟩ := Rule.Progress.state_read (s := s) (key := "day") (pt := 0)
      (t := .nat) full (by decide +kernel)
    obtain ⟨_,rp,_⟩ := Rule.Progress.state_read (s := s) (key := "phase") (pt := 0)
      (t := Casting.textT) full (by decide +kernel)
    have free := from_permission ((fixed _ (by decide)).trans rl) ((fixed _ (by decide)).trans rd)
      ((fixed _ (by decide)).trans rp) o.request o.current (and_yes o.permitted).1
    rw [eq] at free
    simp only [stampOf,fieldAt,Invariant.items,fixed "loop" (by decide),fixed "day" (by decide),
      fixed "phase" (by decide),fixed "friendUses" (by decide)] at free
    simpa only [available,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,List.contains_iff_mem,stampOf,fieldAt,Invariant.items] using free

theorem six_granted {s m : State} {l}
    (verified : verify program = .ok ()) (full : Complete program.schema (snapshot s))
    (phase : s.now.lookup "phase" = some (.key "文本" "6"))
    (src : s.pc = pcAt "六友好") (edge : reviewStep program s policy l = .ok m)
    (mid : m.pc = pcAt "拒绝判定") : Granted s m := by
  obtain ⟨x,seen,_,held⟩ := declaration verified full src edge mid
  obtain ⟨q,input,off⟩ := extracted offer_site (rows_actual (real_sample verified full) [])
  rw [regular,E.pair,eval.eq_5,leader_actual (s := s) (t := s) (real_sample verified full) rfl
    (show grant program.schema 200 .now "leader" = some (.opt Deal.seatT) by decide +kernel),
    absentKey,eval.eq_1] at input
  cases input
  have sub : ["loop","day","phase","friendUses"] ⊆ menuFields := by decide
  exact opportunity verified full (.inr ⟨phase,rfl⟩) (fun _ h => visible200 _ (sub h)) off
    (label := x.1) ⟨_,_,_,rfl,List.mem_map.mpr ⟨x,seen,rfl⟩⟩ held

end Rule.Friendly.Evidence.Gift
