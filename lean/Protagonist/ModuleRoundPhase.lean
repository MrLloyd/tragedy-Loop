import Protagonist.ModulePlacedPhase

/-! 从日历事件、AI 回调的共享节点和轮末不同分支逆推当前阶段的可能位置。 -/
namespace Joint.ModuleSupport.Delta
open Rule Rule.Machine Rule.Space.Safety Rule.Space.Cost Rule.Casting Rule.Deal
  Rule.Deal.Evidence Rule.Progress Rule.Round Rule.Friendly.Evidence Rule.Event.Evidence
set_option maxRecDepth 26000
set_option maxHeartbeats 4500000

def seventh := ["七事件","七完成后","七愚者","七愚者尾","七现象","七步尾",
  "事件尾","事件尾提交","事件尾完成","事件步尾","进入交替"] ++ Phase.sharedKeys
def endingKeys := ["轮末","奖励","快照","分流"]

def gate6 (seven : Bool) := both Friendly.isEnd (if seven then f "eventEnd" else no (f "eventEnd"))

def outsideArc (seven : Bool) (name : String) (allowed : List String) (n : Node) (g : E) :
    Rule.Space.Cost.Target → Bool
  | .jump k =>
    allowed.contains k || Phase.zone k == .inside ||
    preReset n "phase" (.key "文本" "轮初") ||
    Rule.Source.has n "phase" (txt "8") ||
    singleWrite n "phase" phaseAfter ||
    (singleWrite n "phase" Friendly.sixPhase && sameE g (gate6 seven)) ||
    (seven && Phase.ready n && Agree.containsWrite n.effect.patch "phase" Phase.tailValue &&
      sameE g (both (empty Phase.win) Stock.anyDemand)) ||
    (!allowed.contains n.key && (beforePhase name n ||
      (Phase.ready n && Agree.containsWrite n.effect.patch "phase" Phase.tailValue && Phase.starts Phase.stay g)))
  | _ => true

def outsideTest (seven : Bool) (name : String) (allowed : List String) :=
  program.nodes.all fun n => n.effect.exits.all fun x => outsideArc seven name allowed n x.1 (target x.2)

variable {s t : State} {l : Label} {n : Normal} {env : Row} {g : E} {out : Machine.Exit}

theorem tail_fields (e : Transit s t l n env g out)
    (ready : Phase.ready n.node)
    (w : Agree.containsWrite n.node.effect.patch "phase" Phase.tailValue)
    (emptyWin : eval program.library (view n.node.point s) (env ++ n.env)
      (empty Phase.win) = .ok (.b true))
    {b : Bool}
    (demand : eval program.library (view n.node.point s) (env ++ n.env)
      Stock.anyDemand = .ok (.b b)) :
    t.now.lookup "phase" = (if b then some (.key "文本" "轮末") else s.now.lookup "phase") := by
  obtain ⟨mid,v,run,a,seen,agree⟩ := Phase.stage_value e.run e.bound ready w
  have sameWin : eval program.library mid (env ++ n.env) Phase.win =
      eval program.library (view n.node.point s) (env ++ n.env) Phase.win :=
    Progress.frame_read _ agree
  have sameDem : mid.now.lookup "demands" = (view n.node.point s).now.lookup "demands" :=
    agree "demands" (by decide)
  have winner : eval program.library mid (env ++ n.env) (empty Phase.win) = .ok (.b true) := by
    simp only [empty,E.size,E.eq,E.n,eval.eq_1,eval.eq_4,eval.eq_5,sameWin] at emptyWin ⊢
    exact emptyWin
  have now : eval program.library mid (env ++ n.env) Stock.anyDemand = .ok (.b b) := by
    simp only [Stock.anyDemand,empty,E.size,E.eq,E.n,eval.eq_1,no,f,eval.eq_3,eval.eq_4,eval.eq_5,
      readAt,sameDem] at demand ⊢
    exact demand
  rw [Phase.tailValue,Death.eval_cond winner,if_pos rfl,Death.eval_cond now] at run
  cases b
  · change eval _ _ _ (f "phase") = _ at run
    rw [f,eval.eq_3,readAt] at run
    exact a.trans ((need_hit run).symm.trans seen)
  · change eval _ _ _ (txt "轮末") = _ at run
    rw [txt,E.key,eval.eq_1] at run
    cases run
    exact a

theorem atSeven : outsideTest true "7" seventh = true := by decide +kernel
theorem atLast : outsideTest false "轮末" endingKeys = true := by decide +kernel

end Joint.ModuleSupport.Delta
