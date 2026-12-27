import Rules.DealSafetyAffected
namespace Rule.Deal.Evidence
open Casting Rule.Space Rule.Space.Safety Rule.Space.Cost Machine

theorem point_rotate {s u i owner} (verified : verify Round.program = .ok ())
    (same : u.now.lookup "leader" = s.now.lookup "leader")
    (pick : PointOwner s (.call "G5.轮值" (.n i)) owner) :
    PointOwner u (.call "G5.轮值" (.n i)) owner := by
  have see : grant Round.program.schema 20 .now "leader" = some (.opt seatT) := by decide +kernel
  have read : readAt (restrict Round.program.schema 20 (snapshot u)) .now "leader" =
      readAt (restrict Round.program.schema 20 (snapshot s)) .now "leader" := by
    simp only [readAt,restrict,visible_lookup see,snapshot,same]
  obtain ⟨d,rest,hit,key,body⟩ := installed (d := ⟨"G5.轮值","偏移",.nat,seatT,rotate⟩)
    verified (.inr (.inr (List.mem_iff_getElem?.mpr ⟨3,rfl⟩)))
  change locate "G5.轮值" Round.program.library = some (d,rest) at hit
  change d.body = rotate at body
  intro env
  rw [←pick env]
  simp only [eval.eq_9,E.n,eval.eq_1,Bind.bind,Except.bind,Pure.pure,Except.pure]
  rw [hit]
  simp only [body,E.n,eval.eq_1,rotate,Casting.get,E.eq,klist,seat,E.key,v,f,eval.eq_2,eval.eq_3,eval.eq_5,eval.eq_6,read]

theorem turn_next {s u a b c} (verified : verify Round.program = .ok ())
    (same : u.now.lookup "leader" = s.now.lookup "leader") (order : Turn s a b c) :
    Turn u a b c :=
  ⟨order.1,point_rotate verified same order.2.1,point_rotate verified same order.2.2.1,
    point_rotate verified same order.2.2.2⟩

theorem place_here {s key nextKey phase who p waiting xs prior}
    (verified : verify Round.program = .ok ()) (full : Complete Round.program.schema (snapshot s))
    (pc : s.pc = pcAt key) (member : Round.placeAt key nextKey phase who ∈ Round.placement)
    (keyKnown : key ∈ stageKeys) (held : Holds (snapshot s) xs)
    (selected : PointOwner s who p) (daily : Daily xs (p::waiting) prior)
    (bound : prior ≤ 2) (remaining : p ∉ waiting) :
    Progress Round.program s ∧ ∀ l u, step Round.program s l = .ok u →
      u.pc = pcAt nextKey ∧ ∃ ys, Holds (snapshot u) ys ∧
        Daily ys waiting (prior + if p = "J" then 0 else 1) := by
  have active := one_point (fixture _ member) rfl keyKnown s []
  exact place_step verified full (actual_links verified) zones_layout zones_visible pc
    active held (selected []) daily bound remaining

def Playing (k : String) := k ∈ ["后手放置","放置0","放置1","放置2"]

theorem live_placement {s k}
    (verified : verify Round.program = .ok ()) (full : Complete Round.program.schema (snapshot s))
    (pc : s.pc = pcAt k) (ready : ReadyAt s k) (play : Playing k) :
    Progress Round.program s ∧ ∀ l u, step Round.program s l = .ok u →
      u.now.lookup "leader" = s.now.lookup "leader" →
      ∃ dst, u.pc = pcAt dst ∧ ReadyAt u dst := by
  obtain ⟨xs,held,h⟩ := ready
  simp only [Playing,List.mem_cons,List.not_mem_nil,or_false] at play
  rcases play with rfl|rfl|rfl|rfl
  · change ReadyDeck xs at h
    obtain ⟨a,b,c,nd,subset,host,x,y,z⟩ := actual_order verified full
    have order : Turn s a b c := ⟨⟨nd,subset⟩,x,y,z⟩
    have daily := daily_start subset h.1 h.2
    obtain ⟨progress,after⟩ := place_here verified full pc
      (nextKey := "放置0") (phase := "3") (List.mem_iff_getElem?.mpr ⟨0,rfl⟩)
      (by decide) held host daily (by decide) (List.nodup_cons.mp nd).1
    refine ⟨progress,?_⟩
    intro l u e same
    obtain ⟨next,ys,look,deck⟩ := after l u e
    exact ⟨_,next,ys,look,a,b,c,turn_next verified same order,deck⟩
  · change At s xs .one at h
    obtain ⟨a,b,c,order,daily⟩ := h
    have nd := (List.nodup_cons.mp order.1.1)
    have ne : a ≠ "J" := fun e => nd.1 (by simp [e])
    obtain ⟨progress,after⟩ := place_here verified full pc
      (nextKey := "放置1") (phase := "3") (List.mem_iff_getElem?.mpr ⟨1,rfl⟩)
      (by decide) held order.2.1 daily (by decide) (List.nodup_cons.mp nd.2).1
    refine ⟨progress,?_⟩
    intro l u e same
    obtain ⟨next,ys,look,deck⟩ := after l u e
    rw [if_neg ne] at deck
    exact ⟨_,next,ys,look,a,b,c,turn_next verified same order,deck⟩
  · change At s xs .two at h
    obtain ⟨a,b,c,order,daily⟩ := h
    have nd := List.nodup_cons.mp order.1.1
    have ne : b ≠ "J" := fun e => nd.1 (by simp [e])
    obtain ⟨progress,after⟩ := place_here verified full pc
      (nextKey := "放置2") (phase := "3") (List.mem_iff_getElem?.mpr ⟨2,rfl⟩)
      (by decide) held order.2.2.1 daily (by decide) (List.nodup_cons.mp (List.nodup_cons.mp nd.2).2).1
    refine ⟨progress,?_⟩
    intro l u e same
    obtain ⟨next,ys,look,deck⟩ := after l u e
    rw [if_neg ne] at deck
    exact ⟨_,next,ys,look,a,b,c,turn_next verified same order,deck⟩
  · change At s xs .three at h
    obtain ⟨a,b,c,order,daily⟩ := h
    have nd := List.nodup_cons.mp order.1.1
    have ne : c ≠ "J" := fun e => nd.1 (by simp [e])
    obtain ⟨progress,after⟩ := place_here verified full pc
      (nextKey := "翻开") (phase := "4") (List.mem_iff_getElem?.mpr ⟨3,rfl⟩)
      (by decide) held order.2.2.2 daily (by decide) (by simp)
    refine ⟨progress,?_⟩
    intro l u e _
    obtain ⟨next,ys,look,deck⟩ := after l u e
    rw [if_neg ne] at deck
    exact ⟨_,next,ys,look,deck⟩

end Rule.Deal.Evidence
