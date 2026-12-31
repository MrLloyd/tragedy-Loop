import Protagonist.ModuleNoticeRead
import Rules.FriendlyRequestsReady

/-! 合法友好输入的参数来源。沿 201、202、203 的实际前驱查找同一份声明。
    保留⑤、⑥、妹妹的三种不同申请及原始菜单。 -/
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


def Grant (root : State) (u : V) : Prop :=
  ∃ s point env query label, Reach Round.program root s ∧ point ∈ [53,200,205] ∧
    eval Round.program.library (atPoint s point) env (declaredUse query label) = .ok u

theorem granted {g out after}
    (pre : Reach Round.program root s) (e : Transit s after l n env g out)
    (pc : after.pc = pcAt "拒绝判定") : Gift.Valid after (Grant root) := by
  have incoming := incoming_of e pc
  rw [declarations] at incoming
  simp only [List.mem_cons,List.not_mem_nil,or_false] at incoming
  intro u held
  rcases incoming with five|six|sister
  · exact ⟨_,_,_,_,_,pre,by rw [five]; decide,five_use e five pc held⟩
  · exact ⟨_,_,_,_,_,pre,by rw [six]; decide,six_use e six held⟩
  · exact ⟨_,205,_,_,_,pre,by decide,inner_entry e.run e.bound sister _ held⟩

theorem sources {j}
    (init : Flow.beginGame Round.program Round.extra j = .ok root) (pre : Reach Round.program root s)
    (pc : s.pc = pcAt "拒绝判定") : Gift.Valid s (Grant root) := by
  cases pre with
  | initial => rw [initial_pc init] at pc; contradiction
  | extend prior edge =>
    obtain ⟨_,_,_,_,e⟩ := transit Invariant.installed_verify init prior edge
    exact granted prior e pc

theorem approved {j}
    (init : Flow.beginGame Round.program Round.extra j = .ok root) (pre : Reach Round.program root s)
    (pc : s.pc = pcAt "友好发动") : Gift.Valid s (Grant root) := by
  cases pre with
  | initial => rw [initial_pc init] at pc; contradiction
  | extend prior edge =>
    obtain ⟨n,_,_,_,e⟩ := transit Invariant.installed_verify init prior edge
    have incoming := incoming_of e pc
    rw [show Friendly.Evidence.incoming "友好发动" = [slot 3,slot 4] by rfl] at incoming
    have source : n.node.key = "拒绝判定" := by
      rcases List.mem_cons.mp incoming with eq|eq
      · rw [eq];rfl
      · rw [List.mem_singleton.mp eq];rfl
    exact response_or_keep e.run e.bound e.mem (.inr source)
      (sources init prior (e.pc.trans (congrArg pcAt source)))

theorem committed {j}
    (init : Flow.beginGame Round.program Round.extra j = .ok root) (pre : Reach Round.program root s)
    (pc : s.pc = pcAt "友好提交") : Gift.Valid s (Grant root) := by
  cases pre with
  | initial => rw [initial_pc init] at pc; contradiction
  | extend prior edge =>
    obtain ⟨n,_,_,_,e⟩ := transit Invariant.installed_verify init prior edge
    have incoming := incoming_of e pc
    rw [Friendly.Evidence.issued,List.mem_singleton] at incoming
    have before := e.pc
    rw [incoming] at before
    exact response_or_keep e.run e.bound e.mem (.inl (by rw [incoming]; decide +kernel))
      (approved init prior before)

end Joint.ModuleSupport.Notice.Use
