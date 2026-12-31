import Protagonist.ModuleNoticeAnnounce

/-! 从原动作到公开声明。第五阶段写入轮末记录之前的拒绝出口与临时快照上的同一输入共享标记。 -/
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


open Delta

theorem declare_off {x}
    (yes : eval lib snap env isDeclaration = .ok (.b true))
    (other : x ≠ "友好") :
    eval lib snap env (Flow.x.first.eq (txt x)) = .ok (.b false) := by
  rw [isDeclaration,E.eq,eval.eq_5] at yes
  obtain ⟨val,seen,ok⟩ := ok_bind yes
  rw [txt,E.key,eval.eq_1] at ok
  have value : val = .key "文本" "友好" := by
    change (Except.ok (ε:=String) (V.b (val == V.key "文本" "友好"))) = Except.ok (.b true) at ok
    exact beq_iff_eq.mp (V.b.inj (Except.ok.inj ok))
  rw [E.eq,eval.eq_5,seen,value,txt,E.key,eval.eq_1]
  simp [Binary.apply,Bind.bind,Except.bind,Pure.pure,Except.pure,Ne.symm other]

theorem announce_five {row guard out tail}
    (e : Transit s t l n row guard out)
    (h : FromStep s n l ms env mid raw old post wire)
    (pc : t.pc = pcAt "拒绝判定") (node : n.node = stageFive)
    (held : t.now.lookup "activeUse" = some (.just ((holder key).pair tail))) :
    ∃ args, Message.mk who "友好声明" (key.1 :: toString key.2 :: args) ∈ old := by
  have hit : reaches "拒绝判定" (guard,out) := by simp [reaches,e.jump pc]
  have found := List.mem_filter.mpr ⟨e.entry,hit⟩
  rw [node,show stageFive.effect.exits.filter (reaches "拒绝判定") =
    [(Round.isFriend,fiveJump)] by rfl,List.mem_singleton] at found
  cases found
  obtain ⟨_,bound,rfl⟩ := h.values
  rw [e.bound] at bound;cases bound
  have trigger : eval Round.program.library (Source.view mid) (row ++ n.env)
      Round.isFriend = .ok (.b true) := by
    simpa only [Round.isFriend,Flow.x,E.first,E.eq,txt,E.key,Casting.v,eval.eq_5,eval.eq_4,
      eval.eq_2,eval.eq_1] using e.guard
  have exec := h.read
  rw [actual_view h.node,node] at exec
  change eval _ _ _ (E.cond Round.isEnd (Round.endMsg History.author)
    (E.cond Round.isFriend fiveMessage Round.privateArgs)) = _ at exec
  have off : eval Round.program.library (Source.view mid) (row ++ n.env)
      Round.isEnd = .ok (.b false) := declare_off trigger (by decide : "结束" ≠ "友好")
  rw [Death.eval_cond off,if_neg (by decide),Death.eval_cond trigger,if_pos rfl] at exec
  obtain ⟨_,ev,look⟩ := patch_at h e.run (k:="activeUse") (x:=fiveGuard)
    (Agree.containsWrite_mem (by rw [node];decide +kernel))
  rw [held] at look; cases look
  rw [fiveGuard,Death.eval_cond trigger,if_pos rfl,eval.eq_4] at ev
  obtain ⟨_,use,placed⟩ := ok_bind ev;cases placed
  exact (announcement_args (owner:=Deal.seat "J") exec (sequence h.decoded) use).1

theorem announce_six {tail}
    (h : FromStep s n l ms env mid raw old post wire)
    (ran : execute Round.program s n l = .ok t)
    (node : n.node = Friendly.Evidence.slot 0)
    (held : t.now.lookup "activeUse" = some (.just ((holder key).pair tail))) :
    ∃ args, Message.mk who "友好声明" (key.1 :: toString key.2 :: args) ∈ old := by
  obtain ⟨_,ev,look⟩ := patch_at h ran (k:="activeUse")
    (x:=E.cond isDeclaration (.un .just sixUse) absentUse)
    (Agree.containsWrite_mem (by rw [node];decide +kernel))
  rw [held] at look;cases look
  rcases Rule.Progress.or_cond ev with ⟨trigger,on⟩ | ⟨_,bad⟩
  · rw [eval.eq_4] at on
    obtain ⟨_,use,placed⟩ := ok_bind on;cases placed
    have exec := h.read
    rw [actual_view h.node,node] at exec
    change eval _ _ _ sixMessage = _ at exec
    have off : eval Round.program.library (Source.view mid) env isEnd = .ok (.b false) :=
      declare_off trigger (by decide : "结束" ≠ "友好")
    have skip : eval Round.program.library (Source.view mid) env isTree = .ok (.b false) :=
      declare_off trigger (by decide : "能力" ≠ "友好")
    rw [sixMessage,Death.eval_cond off,if_neg (by decide),Death.eval_cond skip,if_neg (by decide)] at exec
    exact (announcement_args exec (sequence h.decoded) use).1
  · rw [absentUse,eval.eq_1] at bad; cases bad

theorem announcing {j tail}
    (init : Flow.beginGame Round.program Round.extra j = .ok root)
    (pre : Reach Round.program root s) (norm : normalize Round.program s = .ok (some n))
    (lab : l ∈ n.labels) (h : FromStep s n l ms env mid raw old post wire)
    (ran : execute Round.program s n l = .ok t)
    (pc : t.pc = pcAt "拒绝判定") (point : n.node.point ∈ [53,200])
    (held : t.now.lookup "activeUse" = some (.just ((holder key).pair tail))) :
    ∃ args, Message.mk who "友好声明" (key.1 :: toString key.2 :: args) ∈ old := by
  obtain ⟨_,_,_,e⟩ := transit_norm init pre norm lab ran
  have inside := incoming_of e pc
  rw [declarations] at inside
  simp only [List.mem_cons,List.not_mem_nil,or_false] at inside
  rcases inside with a|b|c
  · exact announce_five e h pc a held
  · exact announce_six h ran b held
  · rw [c] at point
    exact False.elim ((by decide +kernel : (Friendly.Evidence.slot 10).point ∉ [53,200]) point)


end Joint.ModuleSupport.Notice.Use
