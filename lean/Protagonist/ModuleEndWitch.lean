import Protagonist.ModuleEndKnown

/-! 魔女读取 f₀，结算时即使已经换面也不影响条件。远方不属于四版图，
    对应的正式实物格也因账簿定义域恒为零。 -/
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


namespace InitialZone
variable {z : String} {snap : Snapshot} {lib : Library} {α : Type}

def witch (p : Scope) (a : String) (x : Slot) : Bool :=
  (p.initial a x).front == "魔女" && (p.initial a x).back.isNone

def literal := (v "条件卡").second.eq (single (role "魔女"))
def inBoard := boards.has (Round.atStart arg)
def atTwo := le (.n 2) (Round.areaPlot (Round.atStart arg))
def checkWitch := every [literal,inBoard,atTwo]

theorem initial_face (p : Scope) (x : Slot) (name : String) (rest : Row) :
    eval lib snap (("条件卡",.pair (.key "卡" name) (pair (p.initial name x)))::rest) literal =
      .ok (.b (witch p name x)) := by
  cases back : (p.initial name x).back <;>
    simp [literal,Real.pair,back,role,E.eq,E.first,E.second,E.pair,E.b,E.key,v,single,witch,
      eval.eq_5,eval.eq_4,eval.eq_2,eval.eq_1,need,List.lookup_cons,Bind.bind,Except.bind,
      Unary.apply,Binary.apply,Pure.pure,Except.pure] <;>
    apply Bool.eq_iff_iff.mpr <;> simp

theorem fields (dec : Decoded r g cap i d) (init : Start q (d.json r g) root)
    (reach : Reach Round.program root t) : Fields (view 80 t) r g d := by
  have eq : view 80 t = view 6 t := Event.Evidence.same_view
    (by unfold Event.Evidence.Registered;decide +kernel) (by unfold Event.Evidence.Registered;decide +kernel) _
  rw [eq];exact fields_at dec init reach

theorem f0_witches (dec : Decoded r g cap i d) (init : Start q (d.json r g) root)
    (reach : Reach Round.program root t) (env : Row) :
    eval judgements (view 80 t) env roles = .ok (.many .seq ordT (d.ns.map (initialRow r g d))) := by
  have table := Real.Fields.f0 (Real.cast dec init) (fields dec init reach) true env
  have link : locate "F2.f₀" judgements = locate "F2.f₀" (Ledger.RoleMap.table true) := rfl
  rw [roles,eval.eq_9,link,E.b,eval.eq_1]
  rw [roles,eval.eq_9,E.b,eval.eq_1] at table
  exact table

theorem enough_initial (h : AtEnd root vis.seat e t env raw old)
    (dec : Decoded r g cap i d) (init : Start q (d.json r g) root)
    (notll : g.p.y ≠ "LL.R2") (inside : z ∈ "远方" :: boardNames) {ctx : Row}
    (read : eval judgements (view 80 t) ctx (Round.atStart arg) = .ok (.key "区域" z)) :
    eval judgements (view 80 t) ctx (every [inBoard,atTwo]) =
      .ok (.b (decide (2 ≤ e.start.post.areaPlot g.p.y z))) := by
  have listed : eval judgements (view 80 t) ctx inBoard = .ok (.b (decide (z ∈ boardNames))) := by
    have all : eval judgements (view 80 t) ctx boards =
        .ok (.many .seq areaT (boardNames.map (V.key "区域"))) := by rw [boards,eval.eq_1];rfl
    rw [inBoard,E.has,Death.eval_at_bin _ all read]
    simp only [Binary.apply,Except.ok.injEq,V.b.injEq]
    apply Bool.eq_iff_iff.mpr
    simp
  rw [show every [inBoard,atTwo] = both inBoard (both atTwo (.b true)) from rfl,
    both,Death.eval_cond listed]
  rcases List.mem_cons.mp inside with rfl|mem
  · have zero : e.start.post.areaPlot g.p.y "远方" = 0 := by
      simp [Panel.areaPlot,notll,far_empty h dec init]
    rw [zero,if_neg (by decide),E.b,eval.eq_1];rfl
  · rw [if_pos (decide_eq_true mem)]
    have hit := enough ((h.board dec init).area_plot dec init h.reach (access_80 _) area_80 mem read) 2
    have yes : eval judgements (view 80 t) ctx (.b true) = .ok (.b true) := by rw [E.b,eval.eq_1];rfl
    simpa only [Bool.and_true] using and_eval hit yes

end InitialZone

end Joint.ModuleSupport.Delta
