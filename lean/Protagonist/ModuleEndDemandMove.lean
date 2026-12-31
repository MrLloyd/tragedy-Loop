import Protagonist.ModuleEndDemandHero

/-! 图上所有写 demands 的节点。G3 只改主死位，108 的专门分支
    写主动失败，G4 写死时失败。换日、事件尾、六友好仅追加结束理由。 -/
namespace Joint.ModuleSupport.Delta
open Rule Rule.Machine Rule.Space.Cost Rule.Space.Safety Rule.Progress Rule.Deal.Evidence
  Rule.Deal Rule.Casting SlotRelation CastStage Real Origin Origins
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

variable {a : String} {root u : State} {e : Section}
  {q : Query} {r : Seed} {g : Input} {d : Digits} {cap i : Nat}
  {env : Row} {raw : V} {old : List Message}


open StartRound
variable {s t x y : State} {k : String} {vis : Joint.View} {b : Read}
    {pre tail xs : List Read} {n : Normal} {l : Label} {ms : List Message}


namespace Prior
open Rule.Agree Rule.Source Rule.Event.Evidence
open Rule.Space
variable {mid post : Snapshot} {wire : V} {j : Lean.Json}
  {num cycle : Nat} {title : String} {rs : List Read}
  {lib : Library} {snap : Snapshot} {v1 v2 : V} {expr : E} {val : V}


def direct := E.cond (f "askFailure") (Round.recordLoss (.b true)) (Casting.expr "G3.要求")
def touched := triggers.flatMap (fun t => [t.1,t.1 ++ "提交"])
def onDeath (n : Node) := Tagged.allowed n.point "主人公死亡" &&
    Rule.Source.prior n "demands" && !(n.effect.patch.map Prod.fst).contains "frozenDeath" &&
    (containsWrite n.effect.patch "demands" (Casting.expr "G3.要求") ||
      (n.key == "任意提交" && Rule.Source.prior n "askFailure" &&
       containsWrite n.effect.pre "frozenDeath" (Casting.expr "G3.冻结死亡") &&
       containsWrite n.effect.patch "demands" direct))
def onTrigger (n : Node) := touched.contains n.key && Rule.Source.prior n "demands" &&
    Rule.Source.prior n "deathOrigins" && stableField n "frozenDeath" &&
    containsWrite n.effect.patch "demands" (Casting.expr "G4.死时要求") &&
    sameE n.effect.messages (Casting.expr "G4.死时全消息")
def addReason (k : String) := (Flow.grantOne (txt k)).cat (f "demands")
def stopEntry (gate : E) := E.cond gate (addReason "立即结束") (f "demands")
def exitOnly (n : Node) := !Tagged.allowed n.point "主人公死亡" &&
    (stableField n "demands" || (Rule.Source.prior n "demands" &&
      (containsWrite n.effect.patch "demands" (addReason "最终日完") ||
       containsWrite n.effect.patch "demands" (stopEntry (f "eventEnd")) ||
       containsWrite n.effect.patch "demands" (stopEntry (both Round.isEnd (f "eventEnd"))))))

theorem all_moves : Round.program.nodes.all (fun n =>
    n.key == "复原" || n.key == "轮末" || exitOnly n || onDeath n || onTrigger n) := by decide +kernel

def touchedStep (n : Node) : Rule.Space.Cost.Target → Bool
  | .jump k => !touched.contains k || onDeath n ||
    (touched.contains n.key && stableField n "frozenDeath" && stableField n "demands")
  | _ => true

theorem all_touched : Round.program.nodes.all (fun n =>
    n.effect.exits.all (fun p => touchedStep n (target p.2))) := by decide +kernel

def system (s : State) (snap : Snapshot) :=
  snap.now.lookup "demands" = s.now.lookup "demands" ∧
    ∃ xs, s.now.lookup "demands" = some (.many .seq Casting.textT xs)

theorem sync (init : Flow.beginGame Round.program Round.extra j = .ok root)
    (reach : Reach Round.program root s) (step : FromStep s n l ms env mid raw old post wire)
    (pre : Rule.Source.prior n.node "demands" = true) : system s (Rule.Source.view mid) := by
  obtain ⟨_,read,typed⟩ := (Invariant.reachable_layout init reach).1.1 "demands" _ rfl
  obtain ⟨xs,rfl,_⟩ := typed_many typed
  exact ⟨(visible_lookup (t := seqT Casting.textT) (by rfl) _).trans (step.frame pre),xs,read⟩

theorem system.read (h : system s snap) (k : String) {flag : Bool}
    (value : demand s.now k ↔ flag = true) :
    eval lib snap env ((f "demands").has (txt k)) = .ok (.b flag) := by
  obtain ⟨same,xs,hit⟩ := h
  have ok : xs.contains (.key "文本" k) = flag := by
    apply Bool.eq_iff_iff.mpr
    rw [List.contains_iff_mem]
    simpa only [demand,Invariant.items,hit] using value
  rw [E.has,eval.eq_5,field_now (same.trans hit),txt,E.key,eval.eq_1,← ok];rfl

theorem danger_true (threat : danger snap) :
    eval lib snap env Death.frozen.second.second = .ok (.b true) := by
  obtain ⟨_,_,eq⟩ := threat
  rw [E.second,eval.eq_4,E.second,eval.eq_4,Death.frozen,field_now eq];rfl

theorem safe_false (safe : ¬danger snap) (typed : Complete Round.program.schema mid)
    (same : snap = Rule.Source.view mid) :
    eval lib snap env Death.frozen.second.second = .ok (.b false) := by
  obtain ⟨x,read,ty⟩ := typed.1 "frozenDeath" _ rfl
  obtain ⟨_,_,rfl,_,rest⟩ := typed_pair ty
  obtain ⟨_,_,rfl,_,bit⟩ := typed_pair rest
  obtain ⟨b,rfl⟩ := typed_bit bit
  have eq := (visible_lookup (show Rule.grant Round.program.schema 310 .now "frozenDeath" = some Death.changesTy from rfl) mid.now).trans read
  subst snap
  cases b
  · rw [E.second,eval.eq_4,E.second,eval.eq_4,Death.frozen,field_now eq];rfl
  · exact False.elim (safe ⟨_,_,eq⟩)

end Prior

end Joint.ModuleSupport.Delta
