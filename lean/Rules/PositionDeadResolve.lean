import Rules.EventStockPlace
import Rules.EventKeyArea

/-! G3 的死亡集来自参与联合结算的实位行。请求可以重复或转给从者，
    但最终产生死亡边的卡只能来自同一张冻结盘。 -/
namespace Rule.Position.Dead
open Casting Deal Deal.Evidence Space.Safety Space.Cost Death
set_option maxRecDepth 14000
set_option maxHeartbeats 1050000

def Protected (xs : List V) (result : V) :=
  ∃ a b, result = .pair a b ∧ ∀ card, Has card a → card ∈ xs

theorem Protected.more {xs ys result} (p : Protected xs result) (incl : xs ⊆ ys) :
    Protected ys result := by
  obtain ⟨a,b,e,cover⟩ := p
  exact ⟨a,b,e,fun c h => incl (cover c h)⟩

theorem one_key {lib s env row acc x y item}
    (run : eval lib s (("实际",x)::("卡位",row)::("两项",acc)::env)
      (.one .set (.first (.var "卡位"))) = .ok y)
    (mem : Has item y) : item = Invariant.key row := by
  rw [E.one,eval.eq_4] at run
  obtain ⟨z,e,one⟩ := ok_bind run
  cases one
  obtain ⟨_,_,_,eq,h⟩ := mem
  cases eq
  cases List.mem_singleton.mp h
  simp only [E.first,eval.eq_2,eval.eq_4] at e
  cases row <;> try contradiction
  cases e
  rfl

theorem resolve_covers {lib s a b c out} {xs : List V}
    (source : ∀ row, Has row a → Invariant.key row ∈ xs)
    (run : eval lib s [("全批",V.pair (.pair a b) c)] resolve.body = .ok out) :
    Protected xs out := by
  unfold resolve at run
  rw [eval.eq_7] at run
  obtain ⟨_,_,r⟩ := ok_bind run
  rw [eval.eq_7] at r
  obtain ⟨_,_,r⟩ := ok_bind r
  rw [eval.eq_7] at r
  obtain ⟨u,rows,e⟩ := ok_bind r
  suffices ready : Protected xs u by
    obtain ⟨p,q,rfl,old⟩ := ready
    obtain ⟨_,_,a,_,rfl⟩ := Event.Routes.pair_run e
    simp only [E.first,eval.eq_2,eval.eq_4] at a
    cases a
    exact ⟨_,_,rfl,old⟩
  rw [eval.eq_8] at rows
  obtain ⟨_,src,r⟩ := ok_bind rows
  split at r <;> try contradiction
  obtain ⟨_,ini,loop⟩ := ok_bind r
  simp only [E.first,eval.eq_2,eval.eq_4] at src
  cases src
  refine Agree.accumulates (Protected xs) ?_ loop ?_
  · simp only [E.pair,E.empty,eval.eq_5,eval.eq_1] at ini
    cases ini
    refine ⟨_,_,rfl,?_⟩
    rintro x ⟨_,_,_,eq,h⟩; cases eq; contradiction
  · intro u row next mem old step
    obtain ⟨p,q,rfl,old⟩ := old
    rw [eval.eq_7] at step
    obtain ⟨_,_,body⟩ := ok_bind step
    obtain ⟨_,_,first,_,rfl⟩ := Event.Routes.pair_run body
    refine ⟨_,_,rfl,?_⟩
    intro item h
    rcases Event.Bound.cond_result first with yes | no
    · rcases Agree.from_cat yes h with ⟨_,e,hit⟩|⟨_,e,hit⟩
      · simp only [E.first,eval.eq_2,eval.eq_4] at e
        cases e
        exact old item hit
      · rw [one_key e hit]
        exact source row ⟨_,_,_,rfl,mem⟩
    · simp only [E.first,eval.eq_2,eval.eq_4] at no
      cases no
      exact old item h

def freezeRequest : Formula :=
  ⟨"G3.冻结请求","全请求",bagTy,changesTy,.call resolve.key (protection.pair (v "全请求"))⟩

def Linked (lib : Library) :=
  ∃ ds rs, locate "G3.冻结请求" lib = some (freezeRequest,ds) ∧
    locate resolve.key ds = some (resolve,rs)

theorem from_request {lib s env requests val} (links : Linked lib)
    (run : eval lib s env (.call "G3.冻结请求" requests) = .ok val) :
    Protected (Invariant.located s.now) val := by
  obtain ⟨ds,rs,first,second⟩ := links
  obtain ⟨_,_,body⟩ := Event.Bound.call_result (d := freezeRequest) first run
  unfold freezeRequest at body
  obtain ⟨_,arg,r⟩ := Event.Bound.call_result second body
  obtain ⟨_,_,pair,_,rfl⟩ := Event.Routes.pair_run arg
  obtain ⟨_,_,live,_,rfl⟩ := Event.Routes.pair_run pair
  obtain ⟨_,rows,alive,src,rfl,sub⟩ := Ledger.keep_sublist live
  rw [f,eval.eq_3,readAt] at src
  apply resolve_covers _ r
  rintro row ⟨_,_,_,eq,h⟩
  cases eq
  rw [Invariant.located,Invariant.items,need_hit src]
  exact List.mem_map_of_mem (sub.subset h)

end Rule.Position.Dead
