import Protagonist.ModuleEventTerrain

/-! 301 分离自动读大人物原位与脚本家输入两种来源。
    实际输入须在同一次节点的授权菜单，不用跨步出现的选择消息代替。 -/
namespace Joint.ModuleSupport.Origin
open Rule Rule.Agree Rule.Space.Cost Rule.Space.Safety Rule.Machine
  Rule.Deal Rule.Deal.Evidence Rule.Event.Evidence SlotRelation CastStage Real Delta
open Rule.Casting hiding card
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {q : Query} {r : Seed} {g : Input} {d : Digits} {cap i : Nat}
    {root s u t : State} {n : Normal} {l : Label} {ms : List Message}
    {env : Row} {mid post : Snapshot} {raw wire : V} {old : List Message}
    {a : String} {e : Section} {note key actor : String}

variable {snap : Snapshot} {p : Panel} {w : Row} {x : String} {z : V} {item : Item}


theorem selected {lib dom binding mode vals xs} {input : V}
    (ask : bindOffer lib snap [] (.select History.author Rule.Event.chooseZone) =
      .ok (mode,dom,binding))
    (rows : vals ∈ dom.enumerate) (bound : bindValues binding vals = .ok xs)
    (read : eval lib snap xs Flow.x = .ok input) :
    ∃ choices, eval lib snap [] Rule.Event.chooseZone = .ok choices ∧ Has input choices := by
  simp only [bindOffer,SlotBridge.bindOK] at ask
  obtain ⟨_,_,_,_,_,get,rest⟩ := ask
  split at rest <;> try contradiction
  cases rest
  obtain ⟨x,inside,eq⟩ := List.mem_map.mp rows
  subst vals
  cases bound
  rw [Flow.x,v,eval.eq_2] at read
  cases read
  exact ⟨_,get,_,_,_,rfl,inside⟩

theorem Announcement.selected_input (h : Announcement d root t a e s u n l ms env mid raw old post wire)
    (init : Start q (d.json r g) root)
    (read : eval Round.program.library (Source.view (snapshot s)) env Flow.x = .ok z) :
    ∃ choices, eval Round.program.library (Source.view (snapshot s)) [] Rule.Event.chooseZone =
      .ok choices ∧ Has z choices := by
  have pc := Rule.Event.Evidence.pc_key init.1 h.pre h.norm
  obtain ⟨_,envEq,_,_,offer⟩ := resolve_necessary Invariant.installed_verify
    (Invariant.reachable_layout init.1 h.pre).1 (normalized_at pc h.norm)
  obtain ⟨xs,b,rfl⟩ := h.step.values
  change n.env = [] at envEq
  rw [envEq,List.append_nil] at read
  have values := (Space.Domain.accepts_iff _ _).mp
    (Bool.and_eq_true_iff.mp ((accepts_iff n l).mpr h.legal)).2
  have nodes : n.node ∈ atKey Round.program "七事件" :=
    List.mem_filter.mpr ⟨h.step.node,beq_iff_eq.mpr h.inputs.1⟩
  rw [entry_rows] at nodes
  simp only [List.mem_cons,List.not_mem_nil,or_false] at nodes
  have choices : n.node.offer = .auto ∨ n.node.offer = .select History.author Rule.Event.chooseZone := by
    rcases nodes with eq|eq|eq <;> rw [eq] <;> first | exact .inl rfl | exact .inr rfl
  rw [Source.actual_view h.step.node] at offer
  rcases choices with no|yes
  · rw [no,bindOffer] at offer
    change Except.ok (_,_,_) = Except.ok _ at offer
    have eq := Prod.mk.inj (Prod.mk.inj (Except.ok.inj offer)).2
    rw [←eq.1] at values
    rw [List.mem_singleton.mp (show l.values ∈ [[]] from values)] at b
    rw [←eq.2] at b
    cases b
    rw [Flow.x,v,eval.eq_2] at read
    cases read
  · rw [yes] at offer
    exact selected offer values b read

end Joint.ModuleSupport.Origin
