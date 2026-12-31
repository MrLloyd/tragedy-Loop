import Protagonist.ModuleUseDate
import Protagonist.ModuleEvaluate

/-! 已通过的 203 号声明可在同盘任一绑定环境中按相同参数还原。
    此处不依赖对话外的卡片权限。 -/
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


open Joint.ModuleSupport.Origin
variable {j : Lean.Json}

theorem at_203 (init : Flow.beginGame Round.program Round.extra j = .ok root)
    (reach : Reach Round.program root s) (norm : normalize Round.program s = .ok (some n))
    (h : FromStep s n l ms env mid raw old post wire) (point : n.node.point = 203) :
    s.pc = pcAt "友好提交" ∧ mid = snapshot s := by
  have only : Round.program.nodes.filter (·.point == 203) =
      [Rule.Progress.row "友好提交" 0,Rule.Progress.row "友好提交" 1] := rfl
  have pos : n.node ∈ Round.program.nodes.filter (·.point == 203) :=
    List.mem_filter.mpr ⟨h.node,beq_iff_eq.mpr point⟩
  rw [only,List.mem_cons,List.mem_singleton] at pos
  have known : n.node.key = "友好提交" ∧ n.node.effect.pre = [] := by
    rcases pos with p|p <;> rw [p] <;> exact ⟨rfl,rfl⟩
  obtain ⟨f,pc,_,key,_⟩ := normalized_offer norm
  obtain ⟨j,start⟩ := (Finale.round_prefix init reach).2.resolve_right
    (by rintro ⟨a,b,e⟩; rw [pc] at e; cases e)
  rw [pc] at start
  simp only [pcAt,Control.Cursor.live.injEq,Control.Work.run.injEq] at start
  obtain ⟨_,pre,put⟩ := h.before
  rw [known.2] at pre
  cases pre
  change Except.ok (snapshot s) = _ at put
  exact ⟨by rw [pc,← known.1,key,start.1,start.2]; rfl,(Except.ok.inj put).symm⟩

def Stamped (snap : Snapshot) (k : Key) (z later ps : V) :=
  snap.now.lookup "activeUse" = some (.just ((holder k).pair (z.pair (later.pair ps))))

theorem Stamped.active {k z later ps} (got : Stamped snap k z later ps) :
    eval lib snap env Friendly.active = .ok ((holder k).pair (z.pair (later.pair ps))) := by
  rw [Friendly.active,Casting.get,eval.eq_5,field_now got]
  simp only [emptyUse,Casting.card,Deal.area,txt,Round.args0,E.empty,E.key,E.pair,E.n,eval.eq_1,eval.eq_5]
  rfl

theorem Stamped.actor {k z later ps} (got : Stamped snap k z later ps) :
    eval lib snap env Friendly.actor = .ok (.key "卡" k.1) := by
  rw [Friendly.actor,E.first,E.first,eval.eq_4,eval.eq_4,got.active];rfl

theorem stamp {name : String} {i : Nat} (first : i ≠ 0)
    (test : eval lib snap env (explicit name i) = .ok (.b true))
    (full : ∃ val, snap.now.lookup "activeUse" = some val ∧ Typed val (.opt useT)) :
    ∃ z later ps, Stamped snap (name,i) z later ps := by
  obtain ⟨_,value,nameEq⟩ := Rule.Progress.equal_values test
  rw [byKey,E.pair,eval.eq_5,Casting.card,E.key,E.n,eval.eq_1,eval.eq_1] at nameEq
  cases nameEq
  obtain ⟨_,lookup,ty⟩ := full
  rw [E.first,eval.eq_4,Friendly.active,Casting.get,eval.eq_5,field_now lookup] at value
  simp only [emptyUse,Casting.card,Deal.area,txt,Round.args0,E.empty,E.key,E.pair,E.n,eval.eq_1,eval.eq_5] at value
  rcases typed_opt ty with rfl|⟨_,rfl,t⟩
  · cases value
    contradiction
  · obtain ⟨_,_,rfl,_,t⟩ := typed_pair t
    obtain ⟨_,_,rfl,_,t⟩ := typed_pair t
    obtain ⟨_,_,rfl,_,_⟩ := typed_pair t
    cases value
    exact ⟨_,_,_,lookup⟩


theorem explicit_use (init : Flow.beginGame Round.program Round.extra j = .ok root)
    (pre : Reach Round.program root s) (pc : s.pc = pcAt "友好提交") {name : String}
    (test : Active (Source.view (snapshot s)) (explicit name)) :
    ∃ z later ps, Stamped (Source.view (snapshot s)) (name,1) z later ps ∧
      Grant root ((holder (name,1)).pair (z.pair (later.pair ps))) := by
  have permit : grant Round.program.schema 310 .now "activeUse" = some (.opt useT) := by decide +kernel
  obtain ⟨val,m,t⟩ := Rule.Progress.state_read (Invariant.reachable_layout init pre).1 permit
  have access : (Source.view (snapshot s)).now.lookup "activeUse" = s.now.lookup "activeUse" :=
    visible_lookup permit _
  obtain ⟨z,later,ps,yes⟩ := stamp (i:=1) (by decide) test ⟨_,access.trans m,t⟩
  exact ⟨_,_,_,yes,committed init pre pc _ (access.symm.trans yes)⟩

theorem actual_date (init : Flow.beginGame Round.program Round.extra j = .ok root)
    (pre : Reach Round.program root s) (pc : s.pc = pcAt "友好提交")
    (test : Active (Source.view (snapshot s)) (either (explicit "神灵") (explicit "刑警"))) :
    ∃ n : Nat, ∀ env,
      eval active_lib (Source.view (snapshot s)) env (param 0) = .ok (.key "文本" (toString n)) := by
  obtain ⟨k,z,later,ps,got,req,key⟩ : ∃ k z later ps,
      Stamped (Source.view (snapshot s)) k z later ps ∧
      Grant root ((holder k).pair (z.pair (later.pair ps))) ∧
      (k = ("神灵",1) ∨ k = ("刑警",1)) := by
    rcases actual_branch test with ⟨one,_⟩|two
    · obtain ⟨_,_,_,ok,req⟩ := explicit_use init pre pc one
      exact ⟨_,_,_,_,ok,req,Or.inl rfl⟩
    · obtain ⟨_,_,_,ok,req⟩ := explicit_use init pre pc two
      exact ⟨_,_,_,_,ok,req,Or.inr rfl⟩
  obtain ⟨n,rfl⟩ := date_text init req key
  refine ⟨n,fun e => ?_⟩
  rw [param,argAt,Casting.get,eval.eq_5,nth,eval.eq_5,E.n,eval.eq_1,Friendly.params,
    E.second,E.second,E.second,eval.eq_4,eval.eq_4,eval.eq_4,got.active,txt,E.key,eval.eq_1]
  rfl

end Joint.ModuleSupport.Notice.Use
