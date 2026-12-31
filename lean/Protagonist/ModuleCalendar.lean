import Protagonist.ModuleForget

/-! 从正式 F4.公开日历的实际求值取回每一行。标题和备注保留原序，
    不公开事件键、当事人或其他秘密。 -/
namespace Joint.ModuleSupport.Calendar
open Lean Rule Machine CastStage SlotRelation
open Rule.Casting hiding card

abbrev Date := Nat × String × String

def display (x : CastWire.Entry) : Date := (x.1,x.2.1,x.2.2.1)
def value (x : CastWire.Entry) : V := .pair (.n x.1) (.pair (.key "文本" x.2.1) (.key "文本" x.2.2.1))
def dateT := Ty.nat.pair (Casting.textT.pair Casting.textT)
def item := (v "日历").first.pair ((dayTitle (v "日历")).pair (dayNote (v "日历")))
def body := collect "日历" calendar dateT item
def more (l : Library) (s : Snapshot) (e : Row) (a x : V) :=
  eval l s (("日历",x)::("累计.日历",a)::e) ((acc "日历").cat (.one .seq item))

theorem carry (l : Library) (s : Snapshot) (e : Row) (ds : Make.Calendar) (vs : List V) :
    (ds.map day).foldlM (more l s e) (.many .seq dateT vs) =
      .ok (.many .seq dateT (vs ++ ds.map value)) := by
  induction ds generalizing vs with
  | nil => simp; rfl
  | cons x xs ih =>
    have one : more l s e (.many .seq dateT vs) (day x) =
        .ok (.many .seq dateT (vs ++ [value x])) := by
      simp [more,item,value,acc,v,dayTitle,dayNote,E.cat,E.one,E.first,E.second,E.pair,eval,need,
        List.lookup_cons,day,Bind.bind,Except.bind,Pure.pure,Except.pure,Unary.apply,Binary.apply,V.pack,arrange]
    rw [List.map_cons,List.foldlM_cons,one]
    have tail := ih (vs ++ [value x])
    rw [List.append_assoc] at tail
    exact tail

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1500000 in
theorem linked : Rule.Deal.Evidence.Linked Round.program.library "F4.公开日历" "_单位" body :=
  ⟨_,_,rfl,rfl,rfl⟩

variable {s : Seed} {g : Input} {d : Digits} {cap i : Nat}
    {q : Query} {root : State}

theorem extract_days (s : Seed) (g : Input) (d : Digits) :
    eval Round.program.library (FirstSupport.shot (CastWire.expected s g d)) [] (expr "F4.公开日历") =
      .ok (.many .seq dateT (d.ordered.map value)) := by
  have days (l : Library) (e : Row) :
      eval l (FirstSupport.shot (CastWire.expected s g d)) e calendar =
        .ok (.many .seq dayT (d.ordered.map day)) := by
    rw [Casting.calendar, f, eval]
    change need "缺字段 calendar" ((visibleRow Round.program.schema 0 .now (CastWire.expected s g d)).lookup "calendar") = _
    rw [Rule.Space.Safety.visible_lookup (t := seqT dayT) (by rfl)]
    rfl
  rw [Progress.unit_call linked,body,collect,flat,E.empty,eval.eq_8,days,eval.eq_1]
  exact carry _ _ _ d.ordered []

theorem extract_module (s : Seed) (g : Input) (d : Digits) :
    eval Round.program.library (FirstSupport.shot (CastWire.expected s g d)) [] (.field .now "m") =
      .ok (.key "模组" s.m) := by
  rw [eval]
  change need "缺字段 m" ((visibleRow Round.program.schema 0 .now (CastWire.expected s g d)).lookup "m") = _
  rw [Rule.Space.Safety.visible_lookup (t := .key "模组") (by rfl)]
  rfl

theorem at_root (dec : Decoded s g cap i d) (init : Start q (d.json s g) root) :
    PartialRead.Extends (FirstSupport.shot (CastWire.expected s g d))
      (restrict Round.program.schema 0 (snapshot root)) := by
  have begin := init.1
  unfold Flow.beginGame at begin
  obtain ⟨r,parsed,_⟩ := SlotBridge.bindOK.mp begin
  have same := CastWire.decoded_row dec ((Casting.legal_iff _ _).mp parsed).1
  rw [← same]
  exact RawSupport.extends_initial init.1 parsed

theorem calendar_json (ds : Make.Calendar) :
    fromJson? (Protocol.render (.many .seq dateT (ds.map value))) = .ok (ds.map display) := by
  rw [Protocol.render,List.attach_map_val,List.map_map]
  change Except.map Array.toList (Array.mapM (fromJson? (α := Date)) (ds.map (Protocol.render ∘ value)).toArray) = _
  rw [List.mapM_toArray,CastWire.map_rows (take := display) (by
    intro x
    simp only [Function.comp_apply,Protocol.render,value]
    rfl)]
  change Except.ok (ds.map display).toArray.toList = _
  simp

end Joint.ModuleSupport.Calendar
