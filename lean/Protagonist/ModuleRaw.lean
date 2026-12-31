import Protagonist.ModuleEventNodes

/-! 任何实际正规化和原行上的 F4 发布都给出同一批前置写、中盘及可解码的
    原消息。未经 F4 的原列可从中盘直接取得，冻结侧仍为原来的 s.now。 -/
namespace Joint.ModuleSupport.Origin
open Rule Rule.Agree Rule.Source Rule.Space.Cost Rule.Space.Safety Rule.Machine
  Rule.Deal.Evidence Rule.Casting Rule.Event.Evidence
set_option maxRecDepth 18000
set_option maxHeartbeats 1500000

variable {j : Lean.Json} {root s : State} {n : Normal} {l : Label} {ms : List Message}
    {env : Row} {mid post : Snapshot} {raw wire : V} {old : List Message}

structure FromStep (s : State) (n : Normal) (l : Label) (ms : List Message)
    (env : Row) (mid : Snapshot) (raw : V) (old : List Message) (post : Snapshot) (wire : V) : Prop where
  node : n.node ∈ Round.program.nodes
  values : ∃ xs, bindValues n.binding l.values = .ok xs ∧ env = xs ++ n.env
  before : ∃ writes, writesAt Round.program n.node (snapshot s) env n.node.effect.pre = .ok writes ∧
    install Round.program.schema n.node.point (snapshot s) writes = .ok mid
  read : eval Round.program.library (restrict Round.program.schema n.node.point mid) env
    n.node.effect.messages = .ok raw
  decoded : messages raw = .ok old
  after : ∃ writes, writesAt Round.program n.node mid env n.node.effect.patch = .ok writes ∧
    install Round.program.schema n.node.point mid writes = .ok post
  publish : eval Round.program.library (restrict Round.program.schema n.node.point post)
    [("原消息",raw)] Round.program.publish = .ok wire
  published : messages wire = .ok ms

theorem from_step (init : Flow.beginGame Round.program Round.extra j = .ok root)
    (reach : Reach Round.program root s) (norm : normalize Round.program s = .ok (some n))
    (lab : l ∈ n.labels) (sent : EffectSupport.published s n l.values = .ok ms) :
    ∃ env mid raw old post wire, FromStep s n l ms env mid raw old post wire := by
  obtain ⟨f,pc,mem,_,_,offer⟩ := normalized_offer norm
  obtain ⟨_,check⟩ := verify_checked Invariant.installed_verify mem
  have full := (Invariant.reachable_layout init reach).1
  obtain ⟨_,_,_,compute,domain⟩ := offer_total check full f.env
  rw [offer] at compute
  cases compute
  have rows := (Space.Domain.accepts_iff _ _).mp
    (Bool.and_eq_true_iff.mp ((accepts_iff n l).mpr lab)).2
  obtain ⟨xs,bind,fit⟩ := domain l.values rows
  obtain ⟨raw,post,patch,typed,_⟩ := patch_total (n := n) check full (fit n.env)
  obtain ⟨old,decoded⟩ := decode_messages typed
  simp only [EffectSupport.published,SlotBridge.bindOK] at sent
  obtain ⟨_,b,⟨_,_⟩,r,wire,publish,wireOk⟩ := sent
  cases Except.ok.inj (b.symm.trans bind)
  cases Except.ok.inj (r.symm.trans patch)
  simp only [executePatch,SlotBridge.bindOK] at patch
  obtain ⟨pre,write1,mid,put1,_,read,upd,write2,_,put2,done⟩ := patch
  cases done
  exact ⟨_,mid,_,old,_,wire,mem,⟨_,bind,rfl⟩,⟨pre,write1,put1⟩,read,decoded,
    ⟨upd,write2,put2⟩,publish,wireOk⟩

theorem FromStep.frozen (h : FromStep s n l ms env mid raw old post wire) :
    mid.frozen = s.now ∧ mid.past = s.log.map Machine.Event.after ∧
    post.frozen = s.now ∧ post.past = s.log.map Machine.Event.after := by
  obtain ⟨_,_,a⟩ := h.before
  obtain ⟨_,_,b⟩ := h.after
  exact ⟨(install_frame a).1,(install_frame a).2.1,(install_frame b).1.trans (install_frame a).1,
    (install_frame b).2.1.trans (install_frame a).2.1⟩

theorem FromStep.frame (h : FromStep s n l ms env mid raw old post wire) {k : String}
    (unchanged : prior n.node k = true) : mid.now.lookup k = s.now.lookup k := by
  obtain ⟨_,w,p⟩ := h.before
  apply (install_frame p).2.2 _ (.inl _)
  rw [writes_names w]
  simpa [prior] using unchanged

theorem FromStep.non_event (h : FromStep s n l ms env mid raw old post wire)
    (init : Flow.beginGame Round.program Round.extra j = .ok root)
    (reach : Reach Round.program root s) (pt : n.node.point ≠ 301) :
    InPath Safe kindPath raw := by
  have checked := List.all_eq_true.mp nodes _ h.node
  simp only [nodeOK,Bool.or_eq_true,beq_iff_eq,pt,false_or] at checked
  refine clean_ok (fun _ ok _ _ _ e => library_clean ok e) ?_ (none_acc _) checked h.read
  intro keep
  obtain ⟨x,old,ok⟩ := reachableBatch init reach
  refine ⟨_,?_,ok⟩
  rw [actual_view h.node,Source.view,restrict,visible_lookup
    (t := seqT Event.impactT) (by rfl),h.frame keep,old]

end Joint.ModuleSupport.Origin
