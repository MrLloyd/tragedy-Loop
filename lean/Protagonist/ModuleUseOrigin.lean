import Protagonist.ModuleUseStamp

/-! 有效声明的发动卡由同一菜单从 G5 生者中选出。
    “空能力”默认值不可能伪造正号的发动卡。 -/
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


def Offered (snap : Snapshot) (u : V) :=
  ∃ q label xs, eval offersLib snap [("使用者及内调",q)] offered = .ok xs ∧ Has (.pair label u) xs

theorem offered_or_empty {query label u}
    (run : eval Round.program.library snap env (declaredUse query label) = .ok u) :
    eval Round.program.library snap env emptyUse = .ok u ∨ Offered snap u := by
  rw [declaredUse,Deal.lookup,eval.eq_8] at run
  obtain ⟨_,source,rest⟩ := ok_bind run
  obtain ⟨_,_,raw⟩ := extracted offer_site source
  split at rest <;> try contradiction
  obtain ⟨_,start,rest⟩ := ok_bind rest
  refine accumulates (fun u => eval Round.program.library snap env emptyUse = .ok u ∨ Offered snap u)
    (.inl start) rest ?_
  intro a x b hx ih e
  rcases Event.Bound.cond_result e with hit|prior
  · rw [E.second,eval.eq_4] at hit
    obtain ⟨_,value,stored⟩ := ok_bind hit
    rw [v,eval.eq_2] at value
    cases value
    cases x <;> try contradiction
    cases stored
    exact .inr ⟨_,_,_,raw,_,_,_,rfl,hx⟩
  · rw [v,eval.eq_2] at prior
    cases prior
    exact ih

theorem Offered.has_actor {key : Key} {tail}
    (scope : Ledger.Scope snap.now)
    (made : Offered snap ((holder key).pair tail)) :
    V.key "卡" key.1 ∈ Invariant.entities snap.now := by
  obtain ⟨_,_,_,run,has⟩ := made
  unfold offered at run
  obtain ⟨a,_,_,_,src,member,e1,m1⟩ := unpack run has
  have live := Ledger.in_play ⟨_,_,rfl,rfl,rfl⟩ scope src member
  rw [eval.eq_7] at e1
  obtain ⟨_,_,e1⟩ := ok_bind e1
  obtain ⟨_,_,_,_,_,_,e2,m2⟩ := unpack e1 m1
  rw [eval.eq_7] at e2
  obtain ⟨_,_,e2⟩ := ok_bind e2
  obtain ⟨_,next⟩ := yes_branch e2 m2
  obtain ⟨_,_,_,_,_,_,e3,m3⟩ := unpack next m2
  obtain ⟨_,_,_,_,_,_,e4,m4⟩ := unpack e3 m3
  rw [collect] at e4
  obtain ⟨_,_,_,_,_,_,e5,m5⟩ := unpack e4 m4
  obtain ⟨_,_,eq,_,info⟩ := joined (one_value e5 m5)
  cases eq
  obtain ⟨_,_,same,entry,_⟩ := joined info
  obtain ⟨_,_,tag,who,_⟩ := joined entry
  rw [v,eval.eq_2] at who
  cases who
  rw [(V.pair.inj ((V.pair.inj same).1.trans tag)).1]
  exact live

theorem Grant.actor (dec : Decoded seed g cap i d) (init : Start q (d.json seed g) root)
    {key : Key} {tail} (req : Grant root ((holder key).pair tail)) (first : key.2 ≠ 0) :
    Real.host key.1 ∈ g.names := by
  obtain ⟨s,pt,env,_,_,pre,loc,run⟩ := req
  rcases offered_or_empty run with defaultValue | actual
  · simp only [emptyUse,Casting.card,Deal.area,txt,Round.args0,E.empty,E.key,E.pair,E.n,
      eval.eq_1,eval.eq_5] at defaultValue
    have eq := (V.pair.inj (show V.pair (.pair (.key "卡" "") (.n 0)) _ = _ from
      Except.ok.inj defaultValue)).1
    exact False.elim (first (V.n.inj (V.pair.inj eq).2).symm)
  have access : ∀ pt ∈ [53,200,205],
      grant Round.program.schema pt .now "roster" = some (.many .seq castT) ∧
      grant Round.program.schema pt .now "loc" = some (.many .seq Deal.locT) ∧
      grant Round.program.schema pt .now "dead" = some (.many .seq cardT) := by decide +kernel
  obtain ⟨a,b,c⟩ := access pt loc
  have scope := Ledger.active_scope init.1 pre (Position.reachable_position init.1 pre)
  have here := actual.has_actor (scope_at scope a b c)
  have roster : (atPoint s pt).now.lookup "roster" = s.now.lookup "roster" := visible_lookup a _
  rw [entities_same roster] at here
  exact (Delta.original_host dec init pre _).mp here

end Joint.ModuleSupport.Notice.Use
