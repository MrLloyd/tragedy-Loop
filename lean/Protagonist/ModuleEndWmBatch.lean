import Protagonist.ModuleEndWmFriendly

/-! 311 的增量表达与 509 的绑定表达均在同一预写后的快照上读取。
    509 的强制槽和标志分属两个求值环境，先证明增量不依赖其外层参数。 -/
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


open Rule.Dusk

def linkedRise (lib : Library) := ∃ tail, locate rise.key lib = some (rise,tail)

theorem rise_add (h : Reads s snap) (link : linkedRise lib)
    (num : eval lib snap env expr = .ok (.n cycle)) :
    eval lib snap env (Dusk.up expr) = .ok (.just (.n (gauge s.now + cycle))) := by
  obtain ⟨_,found⟩ := link
  have pair : eval lib snap env (Stock.meter.pair expr) = .ok (.pair (.n (gauge s.now)) (.n cycle)) := by
    rw [E.pair,eval.eq_5,h.meter,num];rfl
  rw [Dusk.up,Stock.mapMeter,Death.eval_cond (h.present _ _),if_pos rfl,eval.eq_4,Death.eval_at_call pair found]
  simp only [Dusk.rise,E.first,E.second,eval.eq_5,eval.eq_4,v,eval.eq_2]
  rfl

def threshold (x : E) := lt (.n 0) x
def meterStep (x : E) := E.cond (threshold x) (Dusk.up x) (f "meter")

theorem flag_at (num : eval lib snap env expr = .ok (.n cycle)) :
    eval lib snap env (threshold expr) = .ok (.b (decide (0 < cycle))) := by
  rw [threshold,lt,eval.eq_5,E.n,eval.eq_1,num];rfl

theorem meter_at (h : Reads s snap) (link : linkedRise lib)
    (num : eval lib snap env expr = .ok (.n cycle)) :
    eval lib snap env (meterStep expr) = .ok (.just (.n (gauge s.now + cycle))) := by
  rw [meterStep,Death.eval_cond (flag_at num)]
  split
  · exact rise_add h link num
  · rename_i bad
    have eq : cycle = 0 := by simp at bad;omega
    rw [eq,Nat.add_zero];exact field_now h.amount

theorem amount_typed (full : Complete program.schema mid) (env : Row)
    (ok : infer program.schema 310 program.library [] "" expr = .ok .nat) :
    ∃ num, eval program.library (Rule.Source.view mid) env expr = .ok (.n num) := by
  obtain ⟨_,read,typed⟩ := Announcement.read_total (env:=env) full Announcement.closed310 ok
  obtain ⟨num,rfl⟩ := typed_nat typed
  exact ⟨num,read⟩

def at311 (n : Node) := write2 n (meterStep Event.totalGain) (added (threshold Event.totalGain))
def at509 (n : Node) := write2 n (Casting.expr "G9.强制槽") (added (threshold (gain batch)))

theorem event_update (h : FromStep s n l ms env mid raw old post wire) (ran : execute program s n l = .ok t)
    (seen : Reads s (Rule.Source.view mid)) (full : Complete program.schema mid)
    (shape : at311 n.node) : Edge s t := by
  obtain ⟨num,input⟩ := amount_typed (expr:=Event.totalGain) full env rfl
  have linked : linkedRise program.library := ⟨_,rfl⟩
  exact recorded h ran shape (meter_at seen linked input) (or_eval (field_now seen.history) (flag_at input))
    (by simp)

theorem gain_same {lib' : Library} {env' : Row} :
    eval lib snap env (gain batch) = eval lib' snap env' (gain batch) := by
  simp only [gain,Dusk.batch,f,eval.eq_8,eval.eq_3,eval.eq_5,v,E.first,E.second,eval.eq_4,
    eval.eq_2,E.n,eval.eq_1,List.lookup_cons,beq_self_eq_true,if_true]

theorem forced_update (h : FromStep s n l ms env mid raw old post wire) (ran : execute program s n l = .ok t)
    (seen : Reads s (Rule.Source.view mid)) (full : Complete program.schema mid)
    (shape : at509 n.node) : Edge s t := by
  obtain ⟨num,input⟩ := amount_typed (expr:=gain batch) full env rfl
  have linked : linkedRise (after program.library "G9.强制槽") := ⟨_,rfl⟩
  have link : Linked program.library "G9.强制槽" "_单位" (afterMeter batch) := ⟨_,_,rfl,rfl,rfl⟩
  have meter : eval program.library (Rule.Source.view mid) env (Casting.expr "G9.强制槽") =
      .ok (.just (.n (gauge s.now + num))) := by
    rw [unit_call link,afterMeter,Death.eval_at_bind ((gain_same (lib':=program.library) (env':=env)).trans input)]
    exact meter_at seen linked (expr:=v "升数") (by rw [v,eval.eq_2];rfl)
  exact recorded h ran shape meter (or_eval (field_now seen.history) (flag_at input)) (by simp)

end Rising

end Joint.ModuleSupport.Delta
