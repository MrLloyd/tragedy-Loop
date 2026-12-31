import Protagonist.ModuleIncidentSeries
import Protagonist.ModuleEndDemandReceipt
import Protagonist.ModuleEndDemandSafe

/-! 原始请求的空目标。即使替死、军人等判断同时参与，主死位为真也必有同一张请求袋中的空目标。 -/
namespace Joint.ModuleSupport.Origin.Incident
open Rule Rule.Machine Rule.Space Rule.Space.Cost Rule.Space.Safety Rule.Progress Rule.Round
  Rule.Casting Rule.Deal Rule.Deal.Evidence Rule.Event.Evidence Delta CastStage SlotRelation
set_option maxRecDepth 24000
set_option maxHeartbeats 2700000
variable {j : Lean.Json} {root s t u x : State} {a : String} {n : Normal} {l : Label}
  {ms : List Message} {env : Row} {mid post : Snapshot} {raw wire : V}
  {old : List Message} {lib : Library} {snap : Snapshot} {pre tail middle late : List Read}
  {e : Section} {r : Read} {z : Seed} {g : Input} {d : Digits} {cap i : Nat}
  {q : Query} {v : Joint.View} {note key actor : String}

open Rule.Position.Dead Track Rule.Friendly.Evidence Rule.Death Rule.Agree
variable {val : V}

theorem denied {protection : V} {xs : List (Nat × V)} (no : .null cardT ∉ xs.map Prod.snd) (run : eval afterResolve snap
    [("全批",V.pair protection (.many .bag requestTy (xs.map rowOf)))] Death.resolve.body = .ok val) :
    ∃ v w, val = .pair v (.pair w (.b false)) := by
  rw [Death.resolve,eval.eq_7] at run
  obtain ⟨_,_,more⟩ := ok_bind run
  rw [eval.eq_7] at more
  obtain ⟨_,_,next⟩ := ok_bind more
  rw [eval.eq_7] at next
  obtain ⟨_,_,result⟩ := ok_bind next
  obtain ⟨_,_,_,r,rfl⟩ := Agree.pair_run result
  obtain ⟨_,_,_,hero,rfl⟩ := Agree.pair_run r
  have link : locate Death.danger.key afterResolve = some (Death.danger,Prior.dangerLib) := rfl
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
    have exactCount := Death.tally_exact lib snap (.null Casting.cardT) xs
    rw [Death.hits,List.count_eq_zero_of_not_mem no] at exactCount
    exact Except.ok.inj (total.symm.trans exactCount)
  subst qty
  simp only [Death.danger,E.first,E.second,eval.eq_5,eval.eq_4,eval.eq_2,eval.eq_1,E.n,need,
    List.lookup_cons,beq_self_eq_true,↓reduceIte,Bind.bind,Except.bind,Pure.pure,Except.pure,
    Unary.apply,Binary.apply] at danger
  cases soldier <;> try contradiction
  simp at danger
  exact ⟨_,_,by rw [← danger]⟩

theorem frozen_safe {xs : List (Nat × V)} (no : .null cardT ∉ xs.map Prod.snd)
    (empty : snap.now.lookup "deathRequests" = some (.many .bag requestTy (xs.map rowOf)))
    (run : eval Round.program.library snap env (Casting.expr "G3.冻结死亡") = .ok val) :
    ∃ v w, val = .pair v (.pair w (.b false)) := by
  obtain ⟨_,_,body⟩ := extracted freeze_link run
  obtain ⟨_,arg,more⟩ := extracted freeze_links.1 body
  rw [field_now empty] at arg;cases arg
  obtain ⟨_,pair,result⟩ := extracted freeze_links.2 more
  obtain ⟨_,_,_,read,rfl⟩ := Agree.pair_run pair
  rw [v,eval.eq_2] at read; cases read
  exact denied no result

def TargetHero (r : Row) :=
  ∃ i, V.pair (.n i) (.null Casting.cardT) ∈ Invariant.items r "deathRequests"

theorem target_hero (dec : Decoded z g cap i d) (init : Start q (d.json z g) root)
    (prev : Reach program root s) (act : ActualStep s t n l ms)
    (h : FromStep s n l ms env mid raw old post wire) (mem : r ∈ slice s a ms)
    (kind : r.kind = "主人公死亡") (field : Rule.Agree.containsWrite n.node.effect.pre
      "frozenDeath" (Casting.expr "G3.冻结死亡") = true) :
    TargetHero s.now := by
  obtain ⟨u,w,held⟩ := Prior.hero_record dec init prev act h mem kind
  obtain ⟨raw,run,read⟩ := h.pre_read field
  rw [Source.view,restrict,visible_lookup (t:=changesTy) (by rfl),read] at held
  cases held
  obtain ⟨_,look,ty⟩ := (Invariant.reachable_layout init.1 prev).1.1 "deathRequests" _ rfl
  obtain ⟨vs,rfl,each⟩ := typed_many ty
  obtain ⟨xs,rfl⟩ := request_list each
  change s.now.lookup "deathRequests" = _ at look
  have some : V.null Casting.cardT ∈ xs.map Prod.snd := by
    apply Classical.byContradiction
    intro no
    have got := (visible_lookup (σ:=program.schema) (pt:=310) (w:=.now) (k:="deathRequests")
      (t:=Death.bagTy) (by rfl) _).trans look
    obtain ⟨_,_,eq⟩ := frozen_safe no got run
    cases eq
  obtain ⟨⟨n,w⟩,whereAt,eq⟩ := List.mem_map.mp some
  cases eq
  exact ⟨n,by rw [Invariant.items,look]; exact List.mem_map_of_mem whereAt⟩

end Joint.ModuleSupport.Origin.Incident
