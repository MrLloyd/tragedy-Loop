import Protagonist.ModuleEndWmBatch

/-! 所有死亡批后处理共用死时来源。按深潜者的实际重数增槽，
    空来源保持原值，与源内其他身份和消息无关。 -/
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

def diverCase (n : Node) := write2 n (Casting.expr "WM.I9/槽") (Casting.expr "WM.I9/上升")

theorem diver_size {ps} (on : KeyDeath.People snap ps) (lib : Library) (env : Row) :
    eval lib snap env diver.size = .ok (.n (ps.filter KeyDeath.rises).length) := by
  rw [E.size,eval.eq_4,KeyDeath.submerged on]
  simp only [Unary.apply,List.length_map,Bind.bind,Except.bind]

theorem diver_empty {ps} (on : KeyDeath.People snap ps) (lib : Library) (env : Row) :
    eval lib snap env (Casting.empty diver) = .ok (.b ((ps.filter KeyDeath.rises).length == 0)) := by
  rw [Casting.empty,E.eq,eval.eq_5,diver_size on,E.n,eval.eq_1]
  simp [Binary.apply,Bind.bind,Except.bind,Pure.pure,Except.pure]
  apply Bool.eq_iff_iff.mpr; simp

theorem death_update (h : FromStep s n l ms env mid raw old post wire) (ran : execute program s n l = .ok t)
    (seen : Reads s (Rule.Source.view mid)) (full : Complete program.schema mid)
    (shape : diverCase n.node) : Edge s t := by
  obtain ⟨ps,on⟩ := KeyDeath.people_at full
  let amount := (ps.filter KeyDeath.rises).length
  have link : Linked program.library "WM.I9/槽" "_单位" diverMeter := ⟨_,_,rfl,rfl,rfl⟩
  have other : Linked program.library "WM.I9/上升" "_单位" diverRise := ⟨_,_,rfl,rfl,rfl⟩
  have linked : linkedRise (after program.library "WM.I9/槽") := ⟨_,rfl⟩
  have meter : eval program.library (Rule.Source.view mid) env (Casting.expr "WM.I9/槽") =
      .ok (.just (.n (gauge s.now + amount))) := by
    rw [unit_call link,diverMeter,Death.eval_cond (diver_empty on _ _)]
    split
    · rename_i yes
      have eq : amount = 0 := beq_iff_eq.mp yes
      rw [eq,Nat.add_zero];exact field_now seen.amount
    · exact rise_add seen linked (diver_size on _ _)
  have alert : eval program.library (Rule.Source.view mid) env (Casting.expr "WM.I9/上升") =
      .ok (.b (flagged s || !(amount == 0))) := by
    rw [unit_call other,diverRise]
    apply or_eval (field_now seen.history)
    rw [no,eval.eq_4,diver_empty on];rfl
  exact recorded h ran shape meter alert (by simp only [Bool.or_eq_true];apply or_congr_right;simp;omega)

end Rising

end Joint.ModuleSupport.Delta
