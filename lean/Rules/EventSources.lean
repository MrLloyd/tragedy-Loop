import Rules.EventProgressBounds
import Finite.EventFresh

/-! 逐一检查写号、用号和读取权限。首次号来自提交前的真实历史长度和
    全部已用号的最大值，不能把结果号与外部步数直接等同。 -/
namespace Rule.Source
open Casting Space.Cost Space.Safety Machine Event.Evidence

set_option maxRecDepth 24000
set_option maxHeartbeats 2000000

def singleKeys := ["轮初提交","轮初附身提交","感应提交","方向提交","增加提交","减少提交",
  "六提交","任意提交","尸密提交","事件尾提交","日末提交","御神木提交","友好提交",
  "调槽提交","友好复活提交","异界复活","异界提交","友好续提交","妹妹外层续提交","友好巫师提交",
  "友好触发增加","友好触发死亡","妹妹外层巫师提交","妹妹外层触发增加","妹妹外层触发死亡"]
def batchKeys := ["五提交","九附身提交","九强制提交"] ++
  (List.range Event.stageCount).map (Event.address "七提交")

def fifthSize := E.cond (empty (f "jointChoice")) (.n 1) (f "jointChoice").size
def series (name : String) (size : E) :=
  collect name (.un .range size) .nat (.bin .add Stock.nowId (v name))
def five := series "五号" fifthSize
def dusk := expr "G9.强制来源"
def event := series "来源序" Event.tracks.size
def one := E.one .seq Stock.nowId
def allUsed := (f "sources").cat (f "used")
def current := one.cat (f "used")
def has (n : Node) (k : String) := Agree.containsWrite n.effect.patch k
def prior (n : Node) (k : String) := !(n.effect.pre.map Prod.fst).contains k
def single (n : Node) (g : E) :=
  has n "serial" Stock.nowId ||
  (sameE g (no Round.hostEnd) && has n "serial" (.cond Round.hostEnd (f "serial") Stock.nowId)) ||
  (sameE g Round.isAct && has n "serial" (.cond Round.isAct Stock.nowId (f "serial"))) ||
  ((sameE g Round.isAct || sameE g (both Round.isEnd Round.dayOver)) && n.effect.pre.isEmpty &&
    has n "serial" (.cond (either Round.isAct Round.dayOver) Stock.nowId (f "serial"))) ||
  (sameE g (both (no Friendly.isEnd) Friendly.isTree) &&
    has n "serial" (.cond Friendly.isTree Stock.nowId (f "serial"))) ||
  (sameE g Friendly.wantsRise && has n "serial" (.cond Friendly.wantsRise Stock.nowId (f "serial")))
def multiple (n : Node) :=
  has n "sources" five || has n "sources" event || has n "sources" dusk
def edgeOK (n : Node) (g : E) : Target → Bool
  | .nested => false
  | .done => true
  | .jump k =>
    (!singleKeys.contains k || (frame n "used" && single n g)) &&
    (!batchKeys.contains k || (frame n "used" && multiple n))

def sourceForms :=
  [one,E.empty .seq .nat,five,event,dusk,
   E.cond Round.hostEnd (f "sources") one,
   E.cond Round.isAct one (f "sources"),
   E.cond (either Round.isAct Round.dayOver) one (f "sources"),
   E.cond Friendly.isTree one (f "sources"),
   E.cond Friendly.wantsRise one (.empty .seq .nat)]
def sourceCheck (n : Node) :=
  frame n "sources" || preReset n "sources" (numbers []) ||
  (prior n "sources" && sourceForms.any (has n "sources"))
def usedCheck (n : Node) :=
  frame n "used" || has n "used" current ||
  (singleKeys.contains n.key && prior n "serial" && has n "used" Stock.usedNext) ||
  (batchKeys.contains n.key && prior n "sources" && has n "used" allUsed)

def check (n : Node) :=
  sourceCheck n && usedCheck n && prior n "used" &&
    n.effect.exits.all (fun e => edgeOK n e.1 (target e.2))

theorem source_nodes : Round.program.nodes.all check = true := by decide +kernel

theorem checked {n} (m : n ∈ Round.program.nodes) :
    sourceCheck n = true ∧ usedCheck n = true ∧ prior n "used" = true ∧
      ∀ g out, (g,out) ∈ n.effect.exits → edgeOK n g (target out) = true := by
  obtain ⟨⟨⟨a,b⟩,c⟩,d⟩ := by
    have h := List.all_eq_true.mp source_nodes _ m
    simp only [check,Bool.and_eq_true] at h
    exact h
  exact ⟨a,b,c,fun g out h => List.all_eq_true.mp d (g,out) h⟩

theorem landing {lib s env tail out n g key}
    (m : n ∈ Round.program.nodes) (e : (g,out) ∈ n.effect.exits)
    (landed : Machine.transfer lib s env tail out = .ok (pcAt key)) :
    edgeOK n g (.jump key) = true := by
  have safe := (checked m).2.2.2 g out e
  match out with
  | .push (.unit ⟨_,[]⟩) => cases landed; exact safe
  | .endGame _ =>
    rw [Machine.transfer] at landed
    obtain ⟨_,_,h⟩ := ok_bind landed
    obtain ⟨seats,_,h⟩ := ok_bind h
    cases seats <;> cases h
  | .push (.unit ⟨_,_::_⟩) | .push (.batch ..) | .push (.thenDo ..) |
    .push (.invoke ..) | .pop | .ret _ => contradiction

theorem source_visible :
    grant Round.program.schema 310 .now "used" = some (.many .seq .nat) ∧
    grant Round.program.schema 310 .past "loop" = some (.many .seq .nat) ∧
    grant Round.program.schema 310 .now "sources" = some (.many .seq .nat) ∧
    grant Round.program.schema 310 .now "serial" = some .nat := by decide +kernel

theorem point_checks : Round.program.nodes.all
    (fun n => (Flow.slots ++ Round.pointBudget).any (fun p => p.1 == n.point)) = true :=
  by decide +kernel

def view (s : Snapshot) := restrict Round.program.schema 310 s
theorem actual_view {n} (m : n ∈ Round.program.nodes) (s : Snapshot) :
    restrict Round.program.schema n.point s = view s := by
  apply same_view _ _ s
  · obtain ⟨p,h,e⟩ := List.any_eq_true.mp (List.all_eq_true.mp point_checks n m)
    exact List.mem_map.mpr ⟨p,h,beq_iff_eq.mp e⟩
  · unfold Registered; decide

end Rule.Source
