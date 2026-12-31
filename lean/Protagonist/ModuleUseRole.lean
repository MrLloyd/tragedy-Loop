import Protagonist.ModuleUsePerson

/-! 按正式声明计算公开的两个参数。密尸与真实角色表互不相交。 -/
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
variable {key : Key} {z later ps : V} {p : Panel} {args : List String}

theorem real_distinct (mem : a ∈ Deal.characterNames) :
    word a ∉ Friend.fakeRows.map Invariant.key :=
  by
    intro h
    obtain ⟨x,known,same⟩ := List.mem_map.mp h
    obtain ⟨z,hz,names⟩ := List.mem_flatMap.mp known
    obtain ⟨n,_,rfl⟩ := List.mem_map.mp names
    change word (z ++ "#" ++ toString n) = word a at same
    have eq := (V.key.inj same).2
    have clean : '#' ∉ a.data := (by decide : ∀ c ∈ Deal.characterNames, '#' ∉ c.data) a mem
    apply clean
    rw [←eq,String.data_append,String.data_append]
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_self ..))

theorem appears (read : eval active_lib snap active_env disclosureName = .ok (word a)) :
    eval active_lib snap active_env (isVirtual disclosureName) =
      .ok (.b (decide (word a ∈ Friend.fakeRows.map Invariant.key))) := by
  rw [isVirtual,E.has,eval.eq_5,fake_entries,read]
  simp [Bind.bind,Except.bind,Binary.apply,Pure.pure,Except.pure]

theorem sent_words
    (who : eval active_lib snap active_env disclosureName = .ok (word a))
    (face : eval active_lib snap active_env disclosedRole = .ok (.key "身份" k))
    (record : Revealed snap args) : args = [a,k] := by
  obtain ⟨_,out,decoded⟩ := record
  have right : eval active_lib snap active_env (Deal.text disclosedRole) = .ok (word k) := by
    rw [Deal.text,eval.eq_4,face];rfl
  simp only [Deal.fields,List.foldr_cons,List.foldr_nil,E.cat,E.one,E.empty,eval.eq_5,
    eval.eq_4,eval.eq_1,who,right] at out
  cases out
  cases decoded
  rfl

def Announced (seed : Seed) (g : Input) (d : Digits) (p : Panel) (a name : String) :=
  (Real.host a ∈ g.names ∧ name = (exactScope seed g d).current p a (Real.slot g d a)) ∨
    a ∉ Deal.characterNames ∧ seed.m = "HSA" ∧ name = (if g.p.y == "HSA.R1" then "丧尸" else "平民")

theorem title_at {r : Row}
    (dec : Decoded seed g cap i d) (init : Start q (d.json seed g) root)
    (board : Real.Board seed g d r p snap)
    (who : TargetKey seed g snap key a)
    (record : Revealed snap args) :
    ∃ name, args = [a,name] ∧ Announced seed g d p a name := by
  have yes := appears who.1
  rcases who.2.2 with ⟨mem,read⟩|⟨md,fake⟩
  · have actual := Real.listed dec init mem
    rw [decide_eq_false (real_distinct actual)] at yes
    have value := board.current mem actual read
    refine ⟨_,sent_words who.1 ?_ record,.inl ⟨mem,rfl⟩⟩
    rw [disclosedRole,Death.eval_cond yes,if_neg (by decide : false ≠ true),value]
  · rw [decide_eq_true fake] at yes
    have condition : eval active_lib snap active_env ((f "y").eq (rule "HSA.R1")) =
        .ok (.b (g.p.y == "HSA.R1")) := by
      rw [E.eq,eval.eq_5,field_now board.main,rule,E.key,eval.eq_1]
      simp [Bind.bind,Except.bind,Binary.apply,Pure.pure,Except.pure]
      apply Bool.eq_iff_iff.mpr
      simp
    refine ⟨_,sent_words who.1 ?_ record,.inr ⟨fun h => real_distinct h fake,md,rfl⟩⟩
    rw [disclosedRole,Death.eval_cond yes,if_pos rfl,Death.eval_cond condition]
    split <;> rw [role,E.key,eval.eq_1] <;> rfl

theorem all_visible (s : State) :
    ∀ k ∈ Real.boardKeys, (Source.view (snapshot s)).now.lookup k = s.now.lookup k := by
  have read : ∀ k ∈ Real.boardKeys, (grant Round.program.schema 310 .now k).isSome := by decide +kernel
  intro k mem
  obtain ⟨ty,ok⟩ := Option.isSome_iff_exists.mp (read k mem)
  exact visible_lookup ok _

end Joint.ModuleSupport.Notice.Use
