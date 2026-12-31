import Protagonist.ModuleUseNames

/-! 菜单中的目标参数随同一声明到达 203，不改名也不串局。 -/
namespace Joint.ModuleSupport.Notice.Use
open Rule Rule.Agree Rule.Source Rule.Space.Cost Rule.Space.Safety Rule.Machine Rule.Deal.Evidence
  Rule.Casting Rule.Friendly Rule.Friendly.Evidence Rule.Friendly.Evidence.Gift
  Rule.Ledger.Friend CastStage SlotRelation
open Rule.Progress (Transit transit)
set_option maxRecDepth 22000
set_option maxHeartbeats 1500000

variable {seed : Seed} {g : Input} {d : Digits} {cap i : Nat} {q : Query}
    {root s t : State} {n : Normal} {l : Label} {ms : List Message}
    {env : Row} {mid post : Snapshot} {raw wire : V} {old : List Message} {m : Message}
    {a k title : String} {u : Read} {lib : Library} {snap : Snapshot}


open Rule.Ledger
variable {key : Key} {z later ps : V} {mode : String}

theorem chosen_target {s user area out ps} {k : Key}
    (scope : Ledger.Scope s.now)
    (game : s.now.lookup "m" = some (.key "模组" mode))
    (actor : V.key "卡" k.1 ∈ Invariant.entities s.now)
    (keyOk : k ∈ reportersAt)
    (run : eval paramsLib s [("申请",V.pair user ((holder k).pair area))] parameters = .ok out)
    (seen : Has ps out) :
    VictimName mode (Invariant.entities s.now) ps := by
  rw [parameters,eval.eq_7] at run
  obtain ⟨p,built,run⟩ := ok_bind run
  rw [eval.eq_7] at run
  obtain ⟨q,union,run⟩ := ok_bind run
  let env : Row := [("友好同区",q),("友好同区他人",p),("申请",user.pair ((holder k).pair area))]
  have tag : eval paramsLib s env holderKey = .ok (holder k) := by
    rw [holderKey,requestArg,E.first,E.second,eval.eq_4,eval.eq_4,v,eval.eq_2];rfl
  have allo : ∀ a, Has a p → a ∈ Invariant.entities s.now :=
    fun a h => source_ok ⟨_,_,rfl,rfl,rfl⟩ scope built h
  have alln : ∀ a, Has a q → a ∈ Invariant.entities s.now := by
    intro a h
    rcases Agree.from_cat union h with ⟨_,one,here⟩|⟨_,rest,there⟩
    · have x := Agree.one_run one here
      simp only [holderKey,requestArg,E.first,E.second,v,eval.eq_2,eval.eq_4] at x
      cases x
      exact actor
    · rw [others,v,eval.eq_2] at rest
      cases rest
      exact allo _ there
  obtain ⟨a,_,vs,_,rfl,_⟩ := keep_sublist built
  change eval paramsLib s env (Gift.expand parameterGroups) = .ok out at run
  rw [pick_body tag] at run
  refine target_cases scope game ?_ ?_ keyOk run seen
  · intro _ x ev h
    rw [neighbors,v,eval.eq_2] at ev
    cases ev
    exact alln _ h
  · intro _ x ev h
    rw [others,v,eval.eq_2] at ev
    cases ev
    exact allo _ h

theorem named_target (dec : Decoded seed g cap i d) (init : Start q (d.json seed g) root)
    (req : Grant root ((holder key).pair (z.pair (later.pair ps))))
    (yes : key ∈ reportersAt) :
    ∃ a tail, ps = .many .seq Casting.textT (word a :: tail) ∧
      (Real.host a ∈ g.names ∨ seed.m = "HSA" ∧ word a ∈ Friend.fakeRows.map Invariant.key) := by
  have pos := (by decide : ∀ k ∈ reportersAt, Prod.snd k ≠ 0) _ yes
  have valid := Grant.actor dec init req pos
  obtain ⟨s,pt,env,_,_,pre,loc,run⟩ := req
  rcases lookup_origin run with defaultValue | ⟨_,_,_,⟨o⟩⟩
  · simp only [emptyUse,Casting.card,Deal.area,txt,Round.args0,E.empty,E.key,E.pair,E.n,eval.eq_1,eval.eq_5] at defaultValue
    have eq := (V.pair.inj (show V.pair (.pair (.key "卡" "") (.n 0)) _ = _ from Except.ok.inj defaultValue)).1
    exact False.elim (pos (V.n.inj (V.pair.inj eq).2).symm)
  have eq := o.value.symm
  simp only [V.pair.injEq] at eq
  obtain ⟨which,_,_,par⟩ := eq
  obtain ⟨arg,req,ran⟩ := extracted params_site o.offered
  obtain ⟨user,pair,h,_,tail⟩ := joined req
  obtain ⟨key_,value,h',keyEq,_⟩ := joined tail
  have same := Except.ok.inj (keyEq.symm.trans o.key)
  rw [h,h',same,which] at ran
  have permit : ∀ p ∈ [53,200,205],
      grant Round.program.schema p .now "roster" = some (.many .seq castT) ∧
      grant Round.program.schema p .now "loc" = some (.many .seq Deal.locT) ∧
      grant Round.program.schema p .now "dead" = some (.many .seq cardT) ∧
      grant Round.program.schema p .now "m" = some scopeT := by decide +kernel
  obtain ⟨ro,lo,dead,mod⟩ := permit _ loc
  have scope := scope_at (active_scope init.1 pre (Position.reachable_position init.1 pre)) ro lo dead
  have game : (atPoint s pt).now.lookup "m" = some (.key "模组" seed.m) :=
    (visible_lookup mod _).trans (configured dec init pre (k:="m") (by decide))
  have names : Invariant.entities (atPoint s pt).now = Invariant.entities s.now :=
    entities_same (visible_lookup ro _)
  have who : V.key "卡" key.1 ∈ Invariant.entities (atPoint s pt).now := by
    rw [names,Delta.original_host dec init pre]
    exact valid
  obtain ⟨a,tail,shape,domain⟩ := chosen_target scope game who yes ran o.mem
  rw [names,Delta.original_host dec init pre] at domain
  exact ⟨_,_,par.symm.trans shape,domain⟩

end Joint.ModuleSupport.Notice.Use
