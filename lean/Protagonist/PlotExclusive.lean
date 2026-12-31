import Protagonist.PlotStageStep

/-! FS 的真实第五阶段增量唯一落到任意提交。覆盖切点在清账前和友好过程中，
    按前一整步的授权排除友好提交，不用牌面是否可见作替代。 -/
namespace Joint.Plot
open Rule Rule.Casting Rule.Deal Rule.Deal.Evidence Rule.Space Rule.Space.Cost
  Rule.Space.Safety Rule.Machine Rule.Progress Rule.Ledger.Power Rule.Round Rule.Event.Evidence
  Rule.Friendly Rule.Friendly.Evidence.Gift
set_option maxRecDepth 26000
set_option maxHeartbeats 2500000

theorem nonBoard_finish {lib snap env z plus}
    (ok : z ∈ boardNames) (issue : eval lib snap env finishGains = .ok plus) : ¬ Adds z plus := by
  rintro ⟨n,m⟩
  rcases or_cond issue with ⟨_,alice⟩ | ⟨_,ordinary⟩
  · obtain ⟨_,_,_,_,_,_,piece,has⟩ := flat_member alice m
    exact not_card ok (adds_at ⟨n,has⟩ piece)
  rcases or_cond ordinary with ⟨_,star⟩ | ⟨_,zero⟩
  · obtain ⟨_,_,_,_,_,_,piece,has⟩ := flat_member star m
    rcases Agree.from_cat piece has with ⟨_,x,h⟩|⟨_,x,h⟩ <;>
      exact not_card ok (adds_at ⟨n,h⟩ x)
  · exact void zero m

def bonusKeys := ["友好触发增加","妹妹外层触发增加"]
def friendBills := "友好提交" :: bonusKeys

def friendWrite (n : Node) : Rule.Space.Cost.Target → Bool
  | .jump k =>
    (!friendBills.contains k ||
      (singleWrite n "adds" (expr "G7.完成增加") ||
       (singleWrite n "adds" (expr "G7.增加") && n.key == "友好发动" && stableField n "phase")))
  | _ => true

def exclusiveCheck (n : Node) :=
  (!(Rule.Ledger.settlement n && inFive.contains n.key) ||
    n.key == "任意提交" || n.key == "五提交" || deathPoints.contains n.point ||
      (friendBills.contains n.key && Rule.Source.prior n "adds")) &&
    n.effect.exits.all (fun p => friendWrite n (target p.2))

theorem exclusiveGraph : program.nodes.all exclusiveCheck = true := by decide +kernel

def completionSite := pureDef "G7.完成增加" Stock.submitT finishGains
def gainSite := pureDef "G7.增加" Stock.submitT gains

theorem friend_excluded {c first t z plus k} (verified : verify program = .ok ())
    (init : Flow.beginGame program extra c = .ok first)
    (reach : Reach program first t) (fs : FSCore t.now) (phase : fifthPhase t) (ok : z ∈ boardNames)
    (dest : t.pc = pcAt k) (key : k ∈ friendBills)
    (write : t.now.lookup "adds" = some plus) : ¬ Adds z plus := by
  cases reach with
  | initial =>
    have eq := same_pc (dest.symm.trans (Finale.initial_control init).2)
    exact False.elim ((by decide : "首队长" ∉ friendBills) (eq ▸ key))
  | @extend s t l prev edge =>
    obtain ⟨n,env,g,out,e⟩ := transit verified init prev edge
    have path := List.all_eq_true.mp (Bool.and_eq_true_iff.mp
      (List.all_eq_true.mp exclusiveGraph _ e.mem)).2 (g,out) e.entry
    rw [e.jump dest] at path
    simp only [friendWrite,List.contains_iff_mem.mpr key,Bool.not_true,Bool.false_or,Bool.and_eq_true,
      Bool.or_eq_true,beq_iff_eq] at path
    rcases path with done|⟨⟨gift,origin⟩,kept⟩
    · obtain ⟨_,run,look⟩ := e.write done
      rw [write] at look
      cases look
      have call : locate completionSite.key program.library =
          some (completionSite,suffix program.library completionSite.key) := rfl
      obtain ⟨_,_,piece⟩ := Event.Bound.call_result call run
      exact nonBoard_finish ok piece
    · obtain ⟨_,run,look⟩ := e.write gift
      rw [write] at look
      cases look
      have call : locate gainSite.key program.library =
          some (gainSite,suffix program.library gainSite.key) := rfl
      obtain ⟨_,_,piece⟩ := Event.Bound.call_result call run
      have stage := fifth_stage verified init prev (fs.before edge)
        ((e.unchanged kept).symm.trans phase) (e.pc.trans (congrArg pcAt origin))
      have same : (view n.node.point s).now.lookup "activeUse" = s.now.lookup "activeUse" := by
        rw [any_view e.mem]
        exact window (t:=.opt useT) (by decide +kernel)
      exact nonBoard_gift (stage.2 (by decide)) same ok piece

theorem Rises.exclusive {c first s t l z}
    (h : Rises s t z) (verified : verify program = .ok ())
    (init : Flow.beginGame program extra c = .ok first) (reach : Reach program first s)
    (edge : step program s l = .ok t) (fs : FSCore s.now) (phase : fifthPhase s)
    (ok : z ∈ boardNames) : s.pc = pcAt "任意提交" := by
  obtain ⟨n,_,_,_,e⟩ := transit verified init reach edge
  have full := (Invariant.reachable_layout init reach).1
  have sale := (h.at_write e full).1
  have covered := (fifth_stage verified init reach fs phase e.pc).1
  have shape := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp exclusiveGraph _ e.mem)).1
  simp only [sale,List.contains_iff_mem.mpr covered,Bool.true_and,Bool.not_true,Bool.false_or,
    Bool.or_eq_true,Bool.and_eq_true,List.contains_iff_mem,beq_iff_eq] at shape
  rcases shape with ((found|forced)|trigger)|⟨friend,prior⟩
  · exact e.pc.trans (congrArg pcAt found)
  · exact False.elim (h.not_forced verified init reach edge ok (e.pc.trans (congrArg pcAt forced)))
  · exact False.elim (h.not_death verified init reach e ok trigger)
  · obtain ⟨_,rd,plus⟩ := h.before e full prior
    exact False.elim (friend_excluded verified init reach fs phase ok e.pc friend rd plus)

end Joint.Plot
