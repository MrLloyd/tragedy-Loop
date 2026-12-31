import Protagonist.ModuleTitleFact

/-! WM 轮末奖励的单条公开标题确定首 X。分开校验守卫与真正带消息的节点。 -/
namespace Joint.ModuleSupport.Notice
open Rule Rule.Agree Rule.Source Rule.Space.Cost Rule.Space.Safety Rule.Machine Rule.Deal.Evidence
  Rule.Casting Rule.Event.Evidence CastStage SlotRelation Origin
set_option maxRecDepth 22000
set_option maxHeartbeats 1500000

variable {seed : Seed} {g : Input} {d : Digits} {cap i : Nat} {q : Query}
    {root s t : State} {n : Normal} {l : Label} {ms : List Message}
    {env : Row} {mid post : Snapshot} {raw wire : V} {old : List Message} {m : Message}
    {a k title : String} {u : Read} {lib : Library} {snap : Snapshot}


def reward_node (n : Node) :=
  n.point != 81 || sameE n.effect.messages Flow.silent ||
    (sameE n.guard Round.reward && sameE n.effect.messages Round.rewardMsg)

theorem reward_nodes : Round.program.nodes.all reward_node = true := by decide +kernel

theorem guard_mode (dec : Decoded seed g cap i d) (init : Start q (d.json seed g) root)
    (reach : Reach Round.program root s)
    (active : eval Round.program.library (Source.view (snapshot s)) env (moduleIs k) = .ok (.b true)) :
    seed.m = k := by
  have scope : (Source.view (snapshot s)).now.lookup "m" = some (.key "模组" seed.m) := by
    rw [Source.view,restrict,visible_lookup
      (show grant Round.program.schema 310 .now "m" = some scopeT from rfl)]
    exact configured dec init reach (show "m" ∈ Casting.layout.map Prod.fst from by decide)
  obtain ⟨_,a,b⟩ := Rule.Progress.equal_values active
  rw [field_now scope] at a
  rw [E.key,eval.eq_1] at b
  cases a
  cases b
  rfl

theorem reward (dec : Decoded seed g cap i d) (init : Start q (d.json seed g) root)
    (reach : Reach Round.program root s) (norm : normalize Round.program s = .ok (some n))
    (h : FromStep s n l ms env mid raw old post wire)
    (point : n.node.point = 81) (inside : m ∈ old) (kind : m.kind = "X") (args : m.args = [title]) :
    seed.m = "WM" ∧ g.p.x.head?.bind (ModuleSupport.titleOf seed.m) = some title := by
  obtain ⟨y,z,mem,_,read⟩ := Tagged.message h.decoded inside
  rw [kind] at mem
  rw [args] at read
  have body := h.read
  rw [actual_view h.node] at body
  have shape := List.all_eq_true.mp reward_nodes _ h.node
  simp only [reward_node,point,bne_self_eq_false,Bool.false_or,Bool.or_eq_true,Bool.and_eq_true] at shape
  rcases shape with nil|⟨guard,emit⟩
  · rw [sameE_eq nil] at body
    exact False.elim (no_message body mem)
  obtain ⟨r,on⟩ := correct_guard init reach norm
  rw [sameE_eq guard] at on
  refine ⟨guard_mode dec init reach (Rule.Progress.checked_both on).1,?_⟩
  rw [sameE_eq emit,Round.rewardMsg] at body
  rcases from_cat body mem with ⟨_,e,seen⟩ | ⟨_,e,seen⟩
  · have bad := (one_message e seen).1
    contradiction
  rcases Event.Bound.cond_result e with yes|no
  · exact first_title (row_mode dec init reach h) (row_side dec init reach h)
      (one_message yes seen).2.2 read
  · exact False.elim (no_message no seen)

end Joint.ModuleSupport.Notice
