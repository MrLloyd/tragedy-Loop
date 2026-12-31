import Protagonist.ModuleEndWmState

/-! 拒绝两条入口共用同一个判定，调槽下降一端按自然数截零。
    两个巫师提交点直接取相同的升槽写入。 -/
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


namespace Rising
open Rule.Agree Rule.Source Rule.Event.Evidence
open Rule.Space
variable {mid post : Snapshot} {wire : V} {j : Lean.Json}
  {num cycle : Nat} {title : String} {rs : List Read}
  {lib : Library} {snap : Snapshot} {v1 v2 : V} {expr : E} {val : V}

open Rule.Friendly Rule.Round


def write2 (n : Node) (amt flag : E) :=
  containsWrite n.effect.patch "meter" amt && containsWrite n.effect.patch "raises" flag
def added (x : E) := either (f "raises") x
def refuse (n : Node) (test : E) :=
  write2 n (.cond test refusalMeter (f "meter")) (added (both test (moduleIs "WM")))
def auto := (Casting.get (nth (Casting.expr "G7.回应")) (act "")).first.eq (txt "拒绝")

theorem refusal {test : E}
    (h : FromStep s n l ms env mid raw old post wire) (ran : execute program s n l = .ok t)
    (seen : Reads s (Rule.Source.view mid)) (shape : refuse n.node test) : Edge s t := by
  obtain ⟨_,read,_⟩ := patch_at h ran (containsWrite_mem (Bool.and_eq_true_iff.mp shape).1)
  rcases or_cond read with ⟨yes,_⟩|⟨no,_⟩
  · have alert := and_eval yes (seen.test _ _ "WM")
    have result := or_eval (field_now seen.history) alert
    have move : eval program.library (Rule.Source.view mid) env
        (.cond test refusalMeter (f "meter")) = .ok (.just (.n (gauge s.now+1))) := by
      rw [Death.eval_cond yes,if_pos rfl,refusalMeter,Death.eval_cond (seen.test _ _ _),if_pos (by decide)]
      exact seen.plus _ _
    exact recorded h ran shape move result (by simp)
  · have alert := and_eval no (seen.test _ _ "WM")
    have result := or_eval (field_now seen.history) alert
    have move : eval program.library (Rule.Source.view mid) env
        (.cond test refusalMeter (f "meter")) = .ok (.just (.n (gauge s.now))) := by
      rw [Death.eval_cond no,if_neg (by decide)];exact field_now seen.amount
    exact recorded h ran shape move result (by simp)

theorem shift (h : FromStep s n l ms env mid raw old post wire) (ran : execute program s n l = .ok t)
    (seen : Reads s (Rule.Source.view mid)) (shape : write2 n.node shifted (added shiftUp)) : Edge s t := by
  obtain ⟨_,read,_⟩ := patch_at h ran (containsWrite_mem (Bool.and_eq_true_iff.mp shape).1)
  rw [shifted,Stock.mapMeter,Death.eval_cond (seen.present _ _),if_pos rfl,eval.eq_4] at read
  obtain ⟨_,test,_⟩ := ok_bind read
  rcases or_cond test with ⟨yes,_⟩|⟨no,_⟩
  · have move : eval program.library (Rule.Source.view mid) env shifted =
        .ok (.just (.n (gauge s.now+1))) := by
      rw [shifted,Stock.mapMeter,Death.eval_cond (seen.present _ _),if_pos rfl,eval.eq_4,
        Death.eval_cond yes,if_pos rfl,inc,eval.eq_5,seen.meter,E.n,eval.eq_1];rfl
    exact recorded h ran shape move (or_eval (field_now seen.history) yes) (by simp)
  · have move : eval program.library (Rule.Source.view mid) env shifted =
        .ok (.just (.n (gauge s.now-1))) := by
      rw [shifted,Stock.mapMeter,Death.eval_cond (seen.present _ _),if_pos rfl,eval.eq_4,
        Death.eval_cond no,if_neg (by decide),sub,eval.eq_5,seen.meter,E.n,eval.eq_1];rfl
    exact recorded h ran shape move (or_eval (field_now seen.history) no)
      (by simp [Nat.not_lt_of_le (Nat.sub_le (gauge s.now) 1)])

def friendly (n : Node) := refuse n auto || refuse n declined ||
    write2 n shifted (added shiftUp) || write2 n increaseMeter (.b true)

theorem active (h : FromStep s n l ms env mid raw old post wire) (ran : execute program s n l = .ok t)
    (seen : Reads s (Rule.Source.view mid)) (shape : friendly n.node) : Edge s t := by
  simp only [friendly,Bool.or_eq_true] at shape
  rcases shape with ((left|right)|term)|wizard
  · exact refusal h ran seen left
  · exact refusal h ran seen right
  · exact shift h ran seen term
  · exact recorded h ran wizard (seen.plus _ _) true_eval (by simp)

end Rising

end Joint.ModuleSupport.Delta
