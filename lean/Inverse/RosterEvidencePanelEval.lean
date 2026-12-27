import Inverse.RosterEvidencePanel

/-! F4.冻结和 F4.当前的面板计算。复原时新发的牌都在手中，
    不在盘面上另造放置、已用或除外行。 -/
namespace Inverse.RosterEvidence
open Rule Casting Deal Deal.Evidence History

set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

variable {lib : Library} {s : Snapshot} {env : Row} {w : View} {d : Data}

private def peopleRows (w : View) : E :=
  let t := v "实体"
  flat "实体" (.field w "loc") rowT
    (cell [txt "角色", text t.first]
      [text t.second, ((E.field w "dead").has t.first).cond (txt "死") (txt "活")])

private theorem positions (h : PanelReads s w d) :
    eval lib s env (peopleRows w) = .ok (panelV (d.places.map placeRow)) := by
  unfold peopleRows
  unfold panelV
  have eq (ps : Places) : (ps.map placeRow).map cellV = ps.flatMap (fun p => [cellV (placeRow p)]) := by
    induction ps with
    | nil => rfl
    | cons a as ih => simp [ih]
  rw [eq]
  apply flat_rows (a := locT) (encode := locationV) (by rw [eval.eq_3,h.loc];rfl)
  intro p _ prev
  refine ⟨rowT,?_⟩
  simp only [cell,fields,E.one,E.cat,E.empty,E.pair,E.first,E.second,E.has,v,txt,E.key,
    text,List.foldr_cons,List.foldr_nil,eval.eq_1,eval.eq_2,eval.eq_3,eval.eq_4,eval.eq_5,
    eval.eq_6,h.dead,List.lookup_cons,beq_self_eq_true,need,Bind.bind,Except.bind,
    Pure.pure,Except.pure,locationV,Unary.apply,Binary.apply]
  rfl

private def zoneRows (w : View) : E :=
  let z := v "牌"
  let zoneK := z.second.first
  let place := text (Casting.get z.second.second (pos "无位置"))
  let owner := text z.first.first
  let face := text z.first.second.first
  let hidden := zoneK.eq (zone "暗置")
  let used := zoneK.eq (zone "已用")
  flat "牌" (.field w "zones") rowT
    ((either hidden (zoneK.eq (zone "明置"))).cond
      (cell [txt "放置", owner, place] [hidden.cond (txt "背") face])
      ((either used (zoneK.eq (zone "除外"))).cond
        (cell [used.cond (txt "已用") (txt "除外"), owner, face] [txt "1"])
        (E.empty .seq rowT)))

private theorem zones (h : PanelReads s w d) :
    eval lib s env (zoneRows w) = .ok (panelV []) := by
  obtain ⟨zs,read,empty⟩ := h.zones
  unfold zoneRows
  have eq : panelV [] = .many .seq rowT (zs.flatMap fun _ => []) := by simp [panelV]
  rw [eq]
  apply flat_rows (a := entryT) (encode := id) (by rw [eval.eq_3,read,List.map_id])
  intro z hz prev
  obtain ⟨id,rfl⟩ := empty z hz
  refine ⟨rowT,?_⟩
  simp only [id_eq,either,E.eq,E.b,E.first,E.second,v,zone,E.key,E.empty,eval.eq_1,eval.eq_2,eval.eq_4,
    eval.eq_5,eval.eq_6,List.lookup_cons,beq_self_eq_true,need,Bind.bind,Except.bind,
    Pure.pure,Except.pure,handValue,Unary.apply,Binary.apply]
  rfl

private theorem cell_one {k z u} (input : eval lib s env u = .ok (.key "文本" z)) :
    eval lib s env (cell [txt k] [u]) = .ok (panelV [([k],[z])]) := by
  simp only [cell,fields,E.one,E.cat,E.empty,E.pair,txt,E.key,List.foldr_cons,List.foldr_nil,
    eval.eq_1,eval.eq_4,eval.eq_5,input,Bind.bind,Except.bind,Pure.pure,Except.pure,
    Unary.apply,Binary.apply];rfl

private theorem some_key {k z value field} {x : Option String}
    (input : readAt s w field = .ok (maybeV (.key z) (V.key z) x)) :
    eval lib s env (whenSome k (.field w field) (.key z value)) = .ok (panelV (optional k x)) := by
  cases x <;>
    simp only [whenSome,present,eval.eq_3,input,maybeV,Option.map,
      Option.getD,eval.eq_4,eval.eq_6,Bind.bind,Except.bind,Pure.pure,Except.pure,
      Unary.apply,if_true,Bool.false_eq_true,if_false]
  · rw [E.empty,eval.eq_1];rfl
  · apply cell_one
    rw [text,eval.eq_4,Casting.get,eval.eq_5,eval.eq_3,input,E.key,eval.eq_1];rfl

private theorem meter (h : PanelReads s w d) :
    eval lib s env (whenSome "槽" (.field w "meter") (.n 0)) =
      .ok (panelV (optional "槽" (d.meter.map toString))) := by
  have read := h.meter
  cases hx : d.meter <;> rw [hx] at read <;>
    simp only [whenSome,present,eval.eq_3,read,maybeV,Option.map,Option.getD,
      eval.eq_4,eval.eq_6,Bind.bind,Except.bind,Pure.pure,Except.pure,Unary.apply,
      if_true,Bool.false_eq_true,if_false]
  · rw [E.empty,eval.eq_1];rfl
  · apply cell_one
    rw [text,eval.eq_4,Casting.get,eval.eq_5,eval.eq_3,read,E.n,eval.eq_1];rfl

end Inverse.RosterEvidence
