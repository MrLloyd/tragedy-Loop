import Protagonist.ModuleUseFlags

/-! 实际 201 前驱必有正号发动卡。六友好按原始全部标签证明，包含有效域尚未筛选的重复声明。 -/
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

open Joint.ModuleSupport.Real Rule.Deal Rule.Ledger Joint.ModuleSupport.Origin
variable {p p' : Panel} {r r' : Row} {xs : List V} {key : Key} {z later ps : V}


open Rule.Friendly.Evidence
def ActiveChoice (s : State) :=
  ∃ key : Key, ∃ rest, key.2 ≠ 0 ∧ s.now.lookup "activeUse" = some (.just ((holder key).pair rest))

theorem fromFive {j} (init : Flow.beginGame Round.program Round.extra j = .ok root)
    (pre : Reach Round.program root s) (pc : s.pc = pcAt "五任意")
    (edge : step Round.program s l = .ok t) (target : t.pc = pcAt "拒绝判定") :
    ActiveChoice t := by
  have full := (Invariant.reachable_layout init pre).1
  obtain ⟨p,key,rest,_,⟨mem,_⟩,put⟩ := five_granted Invariant.installed_verify full
    (Rule.Progress.at_five Invariant.installed_verify init pre pc) pc edge target
  obtain ⟨_,_,name⟩ := List.mem_flatMap.mp mem
  obtain ⟨a,_,idx⟩ := List.mem_flatMap.mp name
  obtain ⟨i,_,e⟩ := List.mem_map.mp idx
  rw [← (V.pair.inj e).2] at put
  exact ⟨(a,i+1),_,by simp,put⟩

theorem fromInner (full : Complete Round.program.schema (snapshot s))
    (pc : s.pc = pcAt "妹妹内调") (edge : step Round.program s l = .ok t) :
    ActiveChoice t := by
  obtain ⟨n,x,_,node,empty,_,run,bind,menu,has⟩ :=
    Rule.Progress.selected_at Invariant.installed_verify full pc edge
      (n:=Friendly.Evidence.slot 10) (who:=ownerGroup) (query:=visibleMenu) rfl rfl
  obtain ⟨rows,payload,ran,seen⟩ := labelled_inner menu has
  have write : ("activeUse",E.un .just relay) ∈ n.node.effect.patch := by
    rw [node]; exact List.mem_iff_getElem?.mpr ⟨1,rfl⟩
  obtain ⟨_,ev,look⟩ := simple_lookup run bind (by rw [node];rfl) write
  rw [node,empty,List.append_nil,eval.eq_4] at ev
  obtain ⟨_,selected,placed⟩ := ok_bind ev
  cases placed
  have inside := relay_from_offer ran seen selected
  obtain ⟨_,_,vs⟩ := extracted offer_site ran
  obtain ⟨_,i,data,eq,_,a,_,rfl⟩ := finite_offer vs inside
  rw [eq] at look
  exact ⟨(a,i+1),data,by simp,look⟩

theorem raw_normal {snap label}
    {u : Sample} (real : Friendly.Evidence.Real snap u)
    (member : label ∈ u.raw)
    (ran : eval lib snap (("输入",label)::env) lastGuard = .ok (.b true)) :
    ∃ x ∈ u.rows, label = x.1 := by
  simp only [Sample.raw,List.mem_cons,List.mem_append,List.mem_map] at member
  rcases member with rfl|tree|⟨x,yes,rfl⟩
  · simp [lastGuard,Friendly.isEnd,Flow.x,E.first,E.eq,txt,E.key,stopV,no,both,
      v,eval.eq_6,eval.eq_2,eval.eq_4,eval.eq_5,eval.eq_1,List.lookup_cons,need,
      Bind.bind,Except.bind,Pure.pure,Except.pure,Binary.apply,Unary.apply,isTree,E.b] at ran
  · obtain ⟨⟨u,rfl⟩,_⟩ := from_tree real.tree ⟨_,_,_,rfl,tree⟩
    simp [lastGuard,Friendly.isEnd,Flow.x,E.first,E.eq,txt,E.key,no,both,
      v,eval.eq_6,eval.eq_2,eval.eq_4,eval.eq_5,eval.eq_1,List.lookup_cons,need,
      Bind.bind,Except.bind,Pure.pure,Except.pure,Binary.apply,Unary.apply,isTree,E.b] at ran
  · exact ⟨_,yes,rfl⟩

theorem fromSix (full : Complete Round.program.schema (snapshot s))
    (pc : s.pc = pcAt "六友好") (edge : step Round.program s l = .ok t)
    (target : t.pc = pcAt "拒绝判定") : ActiveChoice t := by
  obtain ⟨n,label,_,node,empty,_,run,bind,menu,has⟩ :=
    Rule.Progress.selected_at Invariant.installed_verify full pc edge
      (n:=Friendly.Evidence.slot 0) (who:=ownerGroup) (query:=expr "G7.第六阶段") rfl rfl
  obtain ⟨g,out,_,exits,dest,bound,taken⟩ := crossed run target
  rw [bind] at bound;cases bound
  rw [last_guard (node ▸ exits) dest,node] at taken
  have real := real_sample Invariant.installed_verify full
  have current : eval Round.program.library (atPoint s 200) [] (expr "G7.第六阶段") =
      .ok (.many .seq Round.optionT (sample s).raw) :=
    (Rule.Progress.unit_call (body:=sixMenu) ⟨_,_,rfl,rfl,rfl⟩ _ _).trans real.values.1
  cases Except.ok.inj (menu.symm.trans current)
  obtain ⟨_,_,_,e,h⟩ := has
  cases e
  obtain ⟨x,m,rfl⟩ := raw_normal real h taken
  have pos : ("activeUse",E.cond isDeclaration (.un .just sixUse) absentUse) ∈ n.node.effect.patch := by
    rw [node];exact List.mem_iff_getElem?.mpr ⟨3,rfl⟩
  obtain ⟨val,ev,write⟩ := simple_lookup run bind (by rw [node];rfl) pos
  have tag := row_tags Invariant.installed_verify full x m
  rw [node,List.singleton_append,Death.eval_cond (declare_true tag),if_pos rfl,eval.eq_4] at ev
  obtain ⟨_,sel,placed⟩ := ok_bind ev
  rw [Gift.declared Invariant.installed_verify full (by simp) m sel] at placed
  cases placed
  obtain ⟨a,i,_,_,_,positive,_,eq,_⟩ := tag
  rw [eq] at write
  exact ⟨(a,i),_,by exact Nat.ne_of_gt positive,write⟩

theorem active_ready {j}
    (init : Flow.beginGame Round.program Round.extra j = .ok root)
    (pre : Reach Round.program root s) (pc : s.pc = pcAt "拒绝判定") : ActiveChoice s := by
  cases pre with
  | initial => rw [initial_pc init] at pc;contradiction
  | extend prior edge =>
    obtain ⟨_,_,_,_,e⟩ := transit Invariant.installed_verify init prior edge
    have incoming := incoming_of e pc
    rw [declarations] at incoming
    simp only [List.mem_cons,List.not_mem_nil,or_false] at incoming
    have src := e.pc
    have full := (Invariant.reachable_layout init prior).1
    rcases incoming with five|six|sister
    · rw [five] at src;exact fromFive init prior src edge pc
    · rw [six] at src;exact fromSix full src edge pc
    · rw [sister] at src;exact fromInner full src edge

end Joint.ModuleSupport.Notice.Use
