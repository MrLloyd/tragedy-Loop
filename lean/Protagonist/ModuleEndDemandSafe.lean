import Protagonist.ModuleEndDemandSent

/-! 即使有替死域和军人保护，空请求袋中对空目标的联合重数仍是零。
    因而正式死亡联合求出的主死位必为假。 -/
namespace Joint.ModuleSupport.Delta
open Rule Rule.Machine Rule.Space.Cost Rule.Space.Safety Rule.Progress Rule.Deal.Evidence
  Rule.Deal Rule.Casting SlotRelation CastStage Real Origin Origins
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

variable {a : String} {root u : State} {e : Section}
  {q : Query} {r : Seed} {g : Input} {d : Digits} {cap i : Nat}
  {env : Row} {raw : V} {old : List Message}


open StartRound
variable {s t x y : State} {k : String} {vis : Joint.View} {b : Read}
    {pre tail xs : List Read} {n : Normal} {l : Label} {ms : List Message}


namespace Prior
open Rule.Agree Rule.Source Rule.Event.Evidence
open Rule.Space
variable {mid post : Snapshot} {wire : V} {j : Lean.Json}
  {num cycle : Nat} {title : String} {rs : List Read}
  {lib : Library} {snap : Snapshot} {v1 v2 : V} {expr : E} {val : V}


open Rule.Position.Dead Origin.Track Rule.Friendly.Evidence Rule.Death

def dangerLib := after afterResolve Death.danger.key

theorem no_hero {protection : V} (run : eval afterResolve snap
    [("全批",V.pair protection release)] Death.resolve.body = .ok val) :
    ∃ v w, val = .pair v (.pair w (.b false)) := by
  rw [Death.resolve,eval.eq_7] at run
  obtain ⟨_,_,more⟩ := ok_bind run
  rw [eval.eq_7] at more
  obtain ⟨_,_,next⟩ := ok_bind more
  rw [eval.eq_7] at next
  obtain ⟨_,_,result⟩ := ok_bind next
  obtain ⟨_,_,_,r,rfl⟩ := Agree.pair_run result
  obtain ⟨_,_,_,hero,rfl⟩ := Agree.pair_run r
  have link : locate Death.danger.key afterResolve = some (Death.danger,dangerLib) := rfl
  obtain ⟨_,args,danger⟩ := extracted link hero
  obtain ⟨soldier,qty,_,num,rfl⟩ := Agree.pair_run args
  obtain ⟨lib,seen⟩ := direct_links.2
  obtain ⟨_,arg,total⟩ := extracted seen num
  obtain ⟨_,_,batch,none,rfl⟩ := Agree.pair_run arg
  simp [E.second,eval.eq_4,eval.eq_2,need,List.lookup_cons,Bind.bind,Except.bind,
    Pure.pure,Except.pure,Unary.apply] at batch
  rw [eval.eq_1] at none
  cases batch;cases none
  have count : qty = .n 0 := by
    have exactCount : eval lib snap [(countByTarget.arg,V.pair release (.null Casting.cardT))]
        countByTarget.body = .ok (.n 0) := by
      rw [countByTarget,eval.eq_8,eval.eq_4,E.first,eval.eq_4,eval.eq_2,E.n,eval.eq_1]
      rfl
    exact Except.ok.inj (total.symm.trans exactCount)
  subst qty
  simp only [Death.danger,E.first,E.second,eval.eq_5,eval.eq_4,eval.eq_2,eval.eq_1,E.n,need,
    List.lookup_cons,beq_self_eq_true,↓reduceIte,Bind.bind,Except.bind,Pure.pure,Except.pure,
    Unary.apply,Binary.apply] at danger
  cases soldier <;> try contradiction
  simp at danger
  exact ⟨_,_,by rw [← danger]⟩

theorem no_frozen_hero (empty : snap.now.lookup "deathRequests" = some release)
    (run : eval Round.program.library snap env (Casting.expr "G3.冻结死亡") = .ok val) :
    ∃ v w, val = .pair v (.pair w (.b false)) := by
  obtain ⟨_,_,body⟩ := extracted freeze_link run
  obtain ⟨_,arg,more⟩ := extracted freeze_links.1 body
  rw [field_now empty] at arg;cases arg
  obtain ⟨_,pair,result⟩ := extracted freeze_links.2 more
  obtain ⟨_,_,_,read,rfl⟩ := Agree.pair_run pair
  rw [v,eval.eq_2] at read; cases read
  exact no_hero result

end Prior

end Joint.ModuleSupport.Delta
