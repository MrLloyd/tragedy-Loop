import Protagonist.ModuleUseTarget

/-! 203 普通揭示的真值。本人、指定实体和密尸三种来源都从当次授权和
    同一承诺的公开消息读取，不用事后的盘猜测制作身份。 -/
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

def selfKeys : List Key := [("职员",1),("局外人",1),("临时工？",1)]

theorem has_key {rows : List Key}
    (hit : eval lib snap env (skill rows) = .ok (.b true)) :
    ∃ k ∈ rows, eval lib snap env (explicit k.1 k.2) = .ok (.b true) := by
  induction rows with
  | nil => rw [skill,matchesGift,List.map_nil,someOf,List.foldr_nil,E.b,eval.eq_1] at hit;cases hit
  | cons k rows ih =>
    rw [skill,matchesGift,List.map_cons,someOf,List.foldr_cons] at hit
    rcases Rule.Progress.or_cond hit with ⟨yes,_⟩|⟨_,rest⟩
    · cases k;exact ⟨_,List.mem_cons_self ..,yes⟩
    obtain ⟨k,h,ok⟩ := ih rest
    exact ⟨_,List.mem_cons_of_mem _ h,ok⟩

theorem reveal_key {j}
    (init : Flow.beginGame Round.program Round.extra j = .ok root) (pre : Reach Round.program root s)
    (test : Active (Source.view (snapshot s)) normalDisclosure) :
    ∃ k ∈ reporters, ∃ z later ps, Stamped (Source.view (snapshot s)) k z later ps ∧
      ((k ∈ selfKeys ∧ Active (Source.view (snapshot s)) disclosesSelf) ∨
       (k ∈ reportersAt ∧ eval active_lib (Source.view (snapshot s)) active_env disclosesSelf = .ok (.b false))) := by
  have permit : grant Round.program.schema 310 .now "activeUse" = some (.opt useT) := by decide +kernel
  obtain ⟨val,m,t⟩ := Rule.Progress.state_read (Invariant.reachable_layout init pre).1 permit
  have access : (Source.view (snapshot s)).now.lookup "activeUse" = s.now.lookup "activeUse" :=
    visible_lookup permit _
  have full := And.intro (access.trans m) t
  rcases Rule.Progress.or_cond (and_yes test).1 with ⟨yes,_⟩|⟨past,yes⟩
  · obtain ⟨k,h,key⟩ := has_key yes
    obtain ⟨z,l,p,pick⟩ := stamp ((by decide : ∀ k ∈ selfKeys, Prod.snd k ≠ 0) _ h) key ⟨_,full⟩
    exact ⟨k,(by decide : selfKeys ⊆ reporters) h,z,l,p,pick,.inl ⟨h,yes⟩⟩
  obtain ⟨k,h,key⟩ := has_key yes
  obtain ⟨z,l,p,pick⟩ := stamp ((by decide : ∀ k ∈ reportersAt, Prod.snd k ≠ 0) _ h) key ⟨_,full⟩
  exact ⟨k,(by decide : reportersAt ⊆ reporters) h,z,l,p,pick,.inr ⟨h,past⟩⟩

def TargetKey (seed : Seed) (g : Input) (snap : Snapshot) (key : Key) (a : String) :=
  eval active_lib snap active_env disclosureName = .ok (word a) ∧
    (key = ("临时工？",1) → a = "临时工？") ∧
    ((Real.host a ∈ g.names ∧ eval active_lib snap active_env disclosed = .ok (.key "卡" a)) ∨
     (seed.m = "HSA" ∧ word a ∈ Friend.fakeRows.map Invariant.key))

theorem selected_person
    (dec : Decoded seed g cap i d) (init : Start q (d.json seed g) root)
    (pre : Reach Round.program root s) (pc : s.pc = pcAt "友好提交")
    (test : Active (Source.view (snapshot s)) normalDisclosure) :
    ∃ k ∈ reporters, ∃ z later ps a, Stamped (Source.view (snapshot s)) k z later ps ∧
      TargetKey seed g (Source.view (snapshot s)) k a := by
  obtain ⟨k,mem,z,later,ps,got,case_⟩ := reveal_key init.1 pre test
  have raw : s.now.lookup "activeUse" = some (.just ((holder k).pair (z.pair (later.pair ps)))) :=
    (Rule.Progress.window (pt:=310) (s:=s) (t:=.opt useT) (by decide +kernel)).symm.trans got
  have req := committed init.1 pre pc _ raw
  rcases case_ with ⟨self,yes⟩|⟨target,no⟩
  · have actor := Grant.actor dec init req ((by decide : ∀ k ∈ selfKeys, Prod.snd k ≠ 0) _ self)
    refine ⟨k,mem,z,later,ps,k.1,got,?_,fun e => congrArg Prod.fst e,.inl ⟨actor,?_⟩⟩
    · rw [disclosureName,Death.eval_cond yes,if_pos rfl,Deal.text,eval.eq_4,got.actor];rfl
    · rw [disclosed,Death.eval_cond yes,if_pos rfl,got.actor]
  obtain ⟨a,tail,rfl,whereTo⟩ := named_target dec init req target
  have first : eval active_lib (Source.view (snapshot s)) active_env (param 0) = .ok (word a) := by
    simp only [param,argAt,params,Casting.get,nth,txt,E.key,E.n,E.second,eval.eq_5,eval.eq_4,eval.eq_1,got.active]
    rfl
  refine ⟨k,mem,z,later,_,a,got,?_,?_,?_⟩
  · rw [disclosureName,Death.eval_cond no,if_neg (by decide : false ≠ true),first]
  · exact fun same => False.elim ((by decide : ∀ k ∈ reportersAt, k ≠ ("临时工？",1)) _ target same)
  rcases whereTo with h|fake
  · refine .inl ⟨h,?_⟩
    rw [disclosed,Death.eval_cond no,if_neg (by decide : false ≠ true)]
    have ro : grant Round.program.schema 310 .now "roster" = some (.many .seq castT) := by decide +kernel
    obtain ⟨view,roster⟩ := roster_live (active_scope init.1 pre (Position.reachable_position init.1 pre))
      (Invariant.reachable_layout init.1 pre).1 ro (by decide +kernel) (by decide +kernel)
    have link : ListLink active_lib := ⟨⟨_,_,rfl,rfl,rfl⟩,⟨_,_,rfl,rfl,rfl⟩⟩
    refine decode_card link roster view (by decide +kernel) first ?_
    have names : Invariant.entities (Source.view (snapshot s)).now = Invariant.entities s.now :=
      entities_same (visible_lookup ro _)
    rw [names,Delta.original_host dec init pre]
    exact h
  exact .inr fake

end Joint.ModuleSupport.Notice.Use
