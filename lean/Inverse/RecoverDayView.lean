import Inverse.RecoverDayActor

/-! F4 公开日历在真正的正向状态上的值。仅投影日期、公开名、公开说明。 -/
namespace Inverse.RecoverDay
open Lean Rule Rule.Casting Rule.Progress Rule.Space.Safety Rule.Deal.Evidence

set_option maxRecDepth 18000
set_option maxHeartbeats 1500000

private def publicType := Ty.pair .nat (.pair textT textT)

private def projection :=
  collect "日历" calendar publicType
    ((v "日历").first.pair ((dayTitle (v "日历")).pair (dayNote (v "日历"))))

private theorem wired : Linked Round.program.library "F4.公开日历" "_单位" projection :=
  ⟨_,_,rfl,rfl,rfl⟩

def publicValue (x : Entry) : V :=
  .pair (.n x.day.1) (.pair (.key "文本" x.day.2.1) (.key "文本" x.day.2.2))

private theorem flat_day (xs : List Entry) :
    xs.map publicValue = xs.flatMap (fun x => [publicValue x]) := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem read_calendar {xs : List Entry} {s : Snapshot}
    (raw : s.now.lookup "calendar" = some (.many .seq dayT (xs.map Entry.value))) :
    eval Round.program.library s [] (expr "F4.公开日历") =
      .ok (.many .seq publicType (xs.map publicValue)) := by
  rw [unit_call wired,projection,collect,flat_day]
  refine flat_rows (encode := Entry.value) (a := dayT) (xs := xs)
    (by rw [calendar,field_now raw]) ?_
  intro x _ prev
  refine ⟨publicType,?_⟩
  simp only [E.one,E.first,E.second,E.pair,dayTitle,dayNote,v,eval.eq_2,eval.eq_4,eval.eq_5]
  rfl

theorem render_calendar (xs : List Entry) :
    Protocol.render (.many .seq publicType (xs.map publicValue)) = toJson (xs.map Entry.day) := by
  rw [Protocol.render.eq_5,List.attach_map_val]
  change Json.arr ((xs.map publicValue).map Protocol.render).toArray =
    Json.arr ((xs.map Entry.day).toArray.map toJson)
  rw [List.map_toArray,List.map_map,List.map_map]
  congr 2
  apply List.map_congr_left
  intro x _
  simp only [Function.comp_apply,publicValue,Protocol.render.eq_4,Protocol.render.eq_2,
    Protocol.render.eq_3]
  rfl

/-- 与 Protocol.first 实际读取的受限快照和表达式完全一致。 -/
theorem public_calendar {r xs c s t} (raw : Stored r xs)
    (parse : Casting.parse c = .ok r) (init : start c = .ok s)
    (reach : Machine.Reach Round.program s t) :
    (eval Round.program.library (restrict Round.program.schema 0 (Machine.snapshot t))
      [] (expr "F4.公开日历")).map Protocol.render = .ok (toJson (xs.map Entry.day)) := by
  have g : grant Casting.schema 0 .now "calendar" = some (seqT dayT) := rfl
  have g' : grant Round.program.schema 0 .now "calendar" = some (seqT dayT) := by decide +kernel
  have view : (restrict Round.program.schema 0 (Machine.snapshot t)).now.lookup "calendar" =
      some (.many .seq dayT (xs.map Entry.value)) := by
    have src := immutable_view init parse reach (by decide) g
    exact (visible_lookup g' t.now).trans (src.symm.trans ((visible_lookup g r).trans raw))
  rw [read_calendar view]
  simp [Except.map,render_calendar]

end Inverse.RecoverDay
