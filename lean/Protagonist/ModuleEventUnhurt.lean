import Protagonist.ModuleEventDamage

namespace Joint.ModuleSupport.Origin.Track
open Rule Rule.Agree Rule.Space.Cost Rule.Space.Safety Rule.Machine
  Rule.Deal Rule.Deal.Evidence SlotRelation CastStage Real Rule.Source Rule.Progress
open Rule.Casting hiding card
set_option maxRecDepth 26000
set_option maxHeartbeats 2400000

variable {q : Query} {r : Seed} {g : Input} {d : Digits} {cap i : Nat}
    {root s u t : State} {n sel : Normal} {l lbl : Label} {ms : List Message}
    {env en : Row} {mid post : Snapshot} {raw wire : V} {old : List Message}
    {lib : Library} {snap : Snapshot} {out input : V} {a k : String}
    {gate : E} {dest : Machine.Exit}

/-! 对每张实位卡累计，空死亡袋不能留下任何死亡边或耗护。 -/
open Rule.Death Rule.Friendly.Evidence Position.Dead

def afterFreeze := after Round.program.library freezeEntry.key
def afterRequest := after afterFreeze freezeRequest.key
def afterResolve := after afterRequest Death.resolve.key
def afterRedirect := after afterResolve replacementDamage.key

theorem redirect_link : locate replacementDamage.key afterResolve =
    some (replacementDamage,afterRedirect) := rfl
theorem direct_links : DamageLinks afterResolve := ⟨⟨_,rfl⟩,⟨_,rfl⟩⟩
theorem indirect_links : DamageLinks afterRedirect := ⟨⟨_,rfl⟩,⟨_,rfl⟩⟩

def Unhurt (out : V) := ∃ h, out = .pair (.many .set cardT []) (.pair (.many .bag cardT []) h)

theorem no_rows {bag : V} (outside : NoPerson bag) (protection : V)
    (run : eval afterResolve snap [("全批",V.pair protection bag)] Death.resolve.body = .ok out) :
    Unhurt out := by
  rw [Death.resolve,eval.eq_7] at run
  obtain ⟨protectedSet,_,more⟩ := ok_bind run
  rw [eval.eq_7] at more
  obtain ⟨_,redirect,next⟩ := ok_bind more
  obtain ⟨_,args,called⟩ := extracted redirect_link redirect
  obtain ⟨_,_,src,dst,rfl⟩ := Agree.pair_run args
  rw [eval.eq_2] at src dst;cases src;cases dst
  rw [redirect_zero outside indirect_links called,eval.eq_7] at next
  obtain ⟨z,rows,result⟩ := ok_bind next
  have fixed : z = untapped := by
    rw [eval.eq_8] at rows
    obtain ⟨_,_,tail⟩ := ok_bind rows
    split at tail <;> try contradiction
    obtain ⟨_,start,steps⟩ := ok_bind tail
    rw [E.pair,E.empty,E.empty,eval.eq_5,eval.eq_1,eval.eq_1] at start
    cases start
    refine Agree.accumulates (· = untapped) rfl steps ?_
    rintro _ row x _ rfl step
    exact no_injury outside direct_links row x step
  subst z
  obtain ⟨_,_,l,r,rfl⟩ := Agree.pair_run result
  obtain ⟨_,_,g,_,rfl⟩ := Agree.pair_run r
  rw [E.first,eval.eq_4,eval.eq_2] at l; cases l
  rw [E.second,eval.eq_4,eval.eq_2] at g; cases g
  exact ⟨_,rfl⟩

theorem freeze_links :
    locate "G3.冻结请求" afterFreeze = some (freezeRequest,afterRequest) ∧
    locate Death.resolve.key afterRequest = some (Death.resolve,afterResolve) := ⟨rfl,rfl⟩

theorem unhurt_given {bag : V} (outside : NoPerson bag) (empty : snap.now.lookup "deathRequests" = some bag)
    (run : eval Round.program.library snap env (Casting.expr "G3.冻结死亡") = .ok out) :
    Unhurt out := by
  obtain ⟨_,_,body⟩ := extracted freeze_link run
  obtain ⟨_,arg,more⟩ := extracted freeze_links.1 body
  rw [field_now empty] at arg;cases arg
  obtain ⟨_,pair,result⟩ := extracted freeze_links.2 more
  obtain ⟨_,_,_,read,rfl⟩ := Agree.pair_run pair
  rw [v,eval.eq_2] at read; cases read
  exact no_rows outside _ result

theorem unhurt (empty : snap.now.lookup "deathRequests" = some noRequests)
    (run : eval Round.program.library snap env (Casting.expr "G3.冻结死亡") = .ok out) :
    Unhurt out := unhurt_given ⟨[],rfl,by intro x; rfl⟩ empty run

theorem no_fresh {frozen : V} (saved : snap.now.lookup "frozenDeath" = some frozen)
    (safe : Unhurt frozen) (run : eval Round.program.library snap env (Casting.expr "G3.死亡集") = .ok out)
    {x : V} (mem : Has x out) : x ∈ Invariant.items snap.now "dead" := by
  obtain ⟨_,_,body⟩ := extracted dead_link run
  obtain ⟨_,r,h⟩ := Source.cast_mem body mem
  obtain ⟨_,r,h⟩ := Source.cast_mem r h
  rcases Agree.from_cat r h with ⟨_,e,hit⟩|⟨_,e,hit⟩
  · obtain ⟨_,xs,ys,old,rfl,sub⟩ := Ledger.keep_sublist e
    rw [f,eval.eq_3,readAt] at old
    obtain ⟨_,_,_,eq,pos⟩ := hit
    cases eq
    rw [Invariant.items,need_hit old]
    exact sub.subset pos
  obtain ⟨_,rfl⟩ := safe
  obtain ⟨_,e,_,_,_,eq,pos⟩ := Source.cast_mem e hit
  rw [Death.frozen,E.first,f,eval.eq_4,eval.eq_3,readAt,saved] at e
  cases e;cases eq;contradiction

theorem dead_subset (init : Start q (d.json r g) root)
    (before : Before root s t sel lbl en gate dest)
    (act : Delta.ActualStep t u n l ms) (pt : n.node.point = 311)
    (death : t.now.lookup "deathRequests" = some noRequests) :
    Invariant.items u.now "dead" ⊆ Invariant.items s.now "dead" := by
  have reach := Reach.extend before.prev before.actual.raw
  obtain ⟨_,mid,_,_,_,_,h⟩ := from_step init.1 reach act.norm act.lab act.sent
  obtain ⟨⟨⟨prev,prep⟩,update⟩,_⟩ := submit_cases h.node pt
  obtain ⟨_,run,saved⟩ := h.pre_read prep
  have requests : (Source.view (snapshot t)).now.lookup "deathRequests" = some noRequests :=
    (visible_lookup (t:=Death.bagTy) (by decide +kernel) _).trans death
  have frozen := unhurt requests run
  have field : (Source.view mid).now.lookup "frozenDeath" = _ :=
    (visible_lookup (t:=Death.changesTy) (by decide +kernel) _).trans saved
  obtain ⟨_,apply,write⟩ := Delta.patch_at h act.ran (containsWrite_mem update)
  obtain ⟨_,read,ty⟩ := (Invariant.reachable_layout init.1 (.extend reach act.edge)).1.1 "dead" _ rfl
  change u.now.lookup "dead" = _ at read
  rw [write] at read;cases read
  obtain ⟨_,rfl,_⟩ := typed_many ty
  intro x pos
  rw [Invariant.items,write] at pos
  have old := no_fresh field frozen apply (x:=x) ⟨_,_,_,rfl,pos⟩
  rw [Invariant.items,board_visible _ "dead" (by decide),
    h.frame (List.all_eq_true.mp prev "dead" (by decide)),before.unchanged _ (by decide)] at old
  exact old

end Joint.ModuleSupport.Origin.Track
