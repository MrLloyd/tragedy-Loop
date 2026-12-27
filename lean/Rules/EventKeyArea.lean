import Rules.EventKeyAction

namespace Rule.Source
open Casting Space.Cost Space.Safety Deal.Evidence Agree Death
set_option maxRecDepth 6000
set_option maxHeartbeats 600000

def AreaReady (lib : Library) :=
  ∃ inner ls gs, locate areaEffect.key lib = some (areaEffect,inner) ∧
    locate level.key inner = some (level,ls) ∧ locate gather.key inner = some (gather,gs)

theorem no_requests {lib s env k t v id}
    (run : eval lib s env (.empty k t) = .ok v) : Tagged id stampPath v := by
  rw [E.empty,eval.eq_1] at run
  cases run
  rintro x ⟨_,_,_,eq,h⟩
  cases eq; contradiction

theorem request {lib s env k x y v id}
    (run : eval lib s env (E.one k (E.pair x y)) = .ok v)
    (hit : eval lib s env x = .ok id) : Tagged id stampPath v := by
  rw [E.one,eval.eq_4] at run
  obtain ⟨_,pair,one⟩ := ok_bind run
  obtain ⟨_,_,src,_,rfl⟩ := Event.Routes.pair_run pair
  cases Except.ok.inj (hit.symm.trans src)
  cases one
  rintro x ⟨_,_,_,eq,h⟩ a b e
  cases eq
  cases List.mem_singleton.mp h
  cases e
  rfl

theorem cast_mem {lib s env child v x k}
    (run : eval lib s env (.un (.cast k) child) = .ok v) (mem : Has x v) :
    ∃ y, eval lib s env child = .ok y ∧ Has x y := by
  rw [eval.eq_4] at run
  obtain ⟨y,e,one⟩ := ok_bind run
  refine ⟨y,e,?_⟩
  cases y <;> try contradiction
  cases one
  obtain ⟨_,_,_,eq,h⟩ := mem
  cases eq
  refine ⟨_,_,_,rfl,?_⟩
  cases k <;> simpa [arrange] using h

theorem gathered {lib s z id loc result}
    (run : eval lib s [("目标",.pair z (.pair id loc))] gather.body = .ok result) :
    Tagged id stampPath result := by
  unfold gather at run
  simp only [eval.eq_8] at run
  obtain ⟨_,_,rest⟩ := ok_bind run
  split at rest <;> try contradiction
  obtain ⟨_,ini,loop⟩ := ok_bind rest
  refine accumulates (Tagged id stampPath) (no_requests ini) loop ?_
  intro u a next _ old step
  have before : eval lib s [("活卡",a),("请求",u),("目标",.pair z (.pair id loc))]
      (v "请求") = .ok u := by rw [v,eval.eq_2];rfl
  rw [gatherBody] at step
  rcases Event.Bound.cond_result step with yes | no
  · intro x m
    rcases from_cat yes m with ⟨_,e,hit⟩|⟨_,e,hit⟩
    · cases Except.ok.inj (before.symm.trans e); exact old x hit
    · apply request e _ x hit
      simp only [E.first,E.second,eval.eq_2,eval.eq_4];rfl
  · cases Except.ok.inj (before.symm.trans no); exact old

theorem level_sent {lib s r id rs result} (good : Tagged id stampPath rs)
    (run : eval lib s [("分层",.pair r (.pair id rs))] level.body = .ok result) :
    Tagged id stampPath result := by
  intro x mem
  unfold level at run
  obtain ⟨_,cat,m⟩ := cast_mem run mem
  rcases from_cat cat m with ⟨_,e,hit⟩|⟨_,e,hit⟩
  · rcases Event.Bound.cond_result e with yes | no
    · simp only [E.second,eval.eq_2,eval.eq_4] at yes
      cases yes; exact good x hit
    · exact no_requests no x hit
  · rcases Event.Bound.cond_result e with yes | no
    · apply request yes _ x hit
      simp only [E.first,E.second,eval.eq_2,eval.eq_4];rfl
    · exact no_requests no x hit

theorem area_tagged {lib s env x src board id out}
    (links : AreaReady lib) (held : eval lib s env src = .ok id)
    (run : eval lib s env (.call areaEffect.key (E.pair x (E.pair src board))) = .ok out) :
    Tagged id stampPath out := by
  obtain ⟨inner,ls,gs,entry,lvl,all⟩ := links
  obtain ⟨_,pair,e⟩ := Event.Bound.call_result entry run
  obtain ⟨z,_,_,right,rfl⟩ := Event.Routes.pair_run pair
  obtain ⟨_,b,source,_,rfl⟩ := Event.Routes.pair_run right
  cases Except.ok.inj (held.symm.trans source)
  unfold areaEffect at e
  obtain ⟨_,call,l⟩ := Event.Bound.call_result lvl e
  obtain ⟨r,_,_,body,rfl⟩ := Event.Routes.pair_run call
  obtain ⟨_,rs,id1,here,rfl⟩ := Event.Routes.pair_run body
  simp only [E.first,E.second,eval.eq_2,eval.eq_4] at id1
  cases id1
  obtain ⟨_,arg,g⟩ := Event.Bound.call_result all here
  obtain ⟨_,_,_,p,rfl⟩ := Event.Routes.pair_run arg
  obtain ⟨_,_,id2,_,rfl⟩ := Event.Routes.pair_run p
  simp only [E.first,E.second,eval.eq_2,eval.eq_4] at id2
  cases id2
  exact level_sent (gathered g) l

end Rule.Source
