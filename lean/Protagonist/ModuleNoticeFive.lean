import Protagonist.ModuleNoticePermit

/-! 第五阶段声明的两个方向共享五任意真实菜单。临时快照只改轮末记录，本项求值保持不变。 -/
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
variable {v : Joint.View} {after : State}

theorem five_frame (h : FromStep s n l ms env mid raw old post wire)
    (node : n.node = stageFive) :
    agree (Source.view mid) (Source.view (snapshot s)) := by
  obtain ⟨xs,prep,inst⟩ := h.before
  intro k hit
  apply Phase.lifted
  apply (install_frame inst).2.2 k
  left
  rw [writes_names prep,node]
  have diff : k ≠ "finaleRecords" := fun eq =>
    (by decide : "finaleRecords" ∉ inspected) (eq ▸ hit)
  change k ∉ ["finaleRecords"]
  simpa only [List.mem_singleton] using diff

theorem five_ran (h : FromStep s n l ms env mid raw old post wire)
    (node : n.node = stageFive) (mem : m ∈ old) (kind : m.kind = "友好声明") :
    eval Round.program.library (Source.view (snapshot s)) env Round.isFriend = .ok (.b true) ∧
    eval Round.program.library (Source.view mid) env fiveMessage = .ok raw := by
  obtain ⟨_,_,hit,_⟩ := Tagged.message h.decoded mem
  rw [kind] at hit
  have exec := h.read
  rw [actual_view h.node,node] at exec
  change eval _ _ _ (E.cond Round.isEnd (Round.endMsg History.author)
    (E.cond Round.isFriend fiveMessage Round.privateArgs)) = _ at exec
  rcases Rule.Progress.or_cond exec with ⟨_,bad⟩|⟨_,next⟩
  · exact False.elim ((by decide : "选择" ≠ "友好声明") (one_message bad hit).1)
  rcases Rule.Progress.or_cond next with ⟨yes,out⟩|⟨_,bad⟩
  · refine ⟨?_,out⟩
    simpa only [Round.isFriend,Flow.x,E.first,E.eq,txt,E.key,Casting.v,eval.eq_5,eval.eq_4,
      eval.eq_2,eval.eq_1] using yes
  · exact False.elim ((by decide : "选择" ≠ "友好声明") (one_message bad hit).1)

theorem five_case (dec : Decoded seed g cap i d) (init : Start q (d.json seed g) root)
    (seat : v.seat ∈ who)
    (read : ReadAt root t v.seat u s after n l ms env mid raw old post wire m)
    (kind : u.kind = "友好声明") (point : n.node.point = 53) :
    Origins.IdentityOK (observed t q v) (exactScope seed g d) d u := by
  obtain ⟨_,_,_,e⟩ := transit_norm init.1 read.prev read.norm read.lab read.execute
  have node : n.node = stageFive := by
    have hit : n.node ∈ Round.program.nodes.filter (·.point == 53) :=
      List.mem_filter.mpr ⟨e.mem,beq_iff_eq.mpr point⟩
    change n.node ∈ [stageFive] at hit
    exact List.mem_singleton.mp hit
  have pc : s.pc = pcAt "五任意" := by rw [e.pc,node];rfl
  have b := Real.board_at dec init read.prev pc (by decide) (by decide) seat (all_visible s)
  obtain ⟨x,out,menu,seen,rfl⟩ := selected_real init read (aud:=History.author)
    (menu:=Round.endOption.cat (Round.actMenu.cat fiveMenu)) (by rw [node];rfl)
  obtain ⟨trigger,ann⟩ := five_ran read.origin node read.inside (read.name.trans kind)
  obtain ⟨_,_,orig,inside⟩ := labelled_five menu seen trigger
  have use := ann
  rw [fiveMessage,announcement,eval.eq_7] at use
  obtain ⟨val,used,_⟩ := ok_bind use
  have checked := used
  have frame := five_frame read.origin node
  rw [sameEval frame (sameAll frame safeHelpers) (show safeTerm fiveUse = true by decide +kernel)] at checked
  obtain ⟨rows,issued⟩ := checked_five orig inside checked
  obtain ⟨o⟩ := from_offer rows issued
  obtain ⟨_,_,_,eq,_,name,_,rfl⟩ := finite_offer rows issued
  have actor : o.a = V.key "卡" name := (V.pair.inj (V.pair.inj (o.value.symm.trans eq)).1).1
  have actual : val = (holder (name,o.i+1)).pair (o.z.pair (o.later.pair o.params)) := by
    exact o.value.trans (by rw [actor];rfl)
  rw [actual] at used checked
  have valid : Grant root ((holder (name,o.i+1)).pair (o.z.pair (o.later.pair o.params))) := by
    refine ⟨s,n.node.point,[("输入",x)],regular (Deal.seat "J"),Flow.x,read.prev,by rw [point];decide,?_⟩
    rw [atPoint,actual_view read.origin.node]
    exact checked
  have mem := Grant.actor dec init valid (by simp)
  obtain ⟨args,record⟩ := (announcement_args (owner:=Deal.seat "J") ann
    (sequence read.origin.decoded) used).2 m read.inside (read.name.trans kind)
  have msg : u.msg = ("友好声明",name :: toString (o.i+1) :: args) := by
    rw [← read.args,read.name,kind,record];rfl
  rw [Origins.IdentityOK,msg]
  let c := exactScope seed g d
  change if u.prior.phase == "5" && (!c.names.contains "妹妹" || name == "妹妹") then
    Origins.At c name (CanDeclare c u.prior name (toString (o.i+1))) else True
  split
  · refine ⟨_,by rw [Origins.slot_one b.cast mem];rfl,?_⟩
    change CanDeclare (exactScope seed g d) u.prior name (toString (o.i+1)) (Real.slot g d name) = true
    have stay := intact_step dec init seat read (by rw [point];decide)
    have ok := five_permission dec init read.prev b o actor mem
    simp only [CanDeclare,Scope.ignores,Panel.uneasy,Panel.friendly,stay.current,stay.left]
    exact ok
  · trivial


end Joint.ModuleSupport.Notice.Use
