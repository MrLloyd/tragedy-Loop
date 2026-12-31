import Protagonist.PlotPanelToken
import Protagonist.PlotSettled

/-! 角色格按本侧 settledLoc 或 loc 单独读取，需在同一公开行取得区域、死活。 -/
namespace Joint.Plot
open Rule Rule.Casting Rule.Deal Rule.Deal.Evidence Rule.Space.Cost Rule.Space.Safety Rule.Machine
open Joint.ModuleSupport.Delta
set_option maxRecDepth 25000
set_option maxHeartbeats 2600000

theorem fieldWith {lib : Library} {snap : Snapshot} {env : Row} {w : Rule.View} {k : String} {u : V}
    (r : eval lib snap ModuleSupport.Origin.unitEnv (.field w k) = .ok u) :
    eval lib snap env (.field w k) = .ok u := by
  rw [eval.eq_3] at r ⊢
  exact r

def shown (r : Row) : List V :=
  if (Invariant.items r "settledLoc").isEmpty then Invariant.items r "loc" else Invariant.items r "settledLoc"

def shownBody (w : Rule.View) : E :=
  let a := v "实体"
  History.cell [txt "角色", text a.first]
    [text a.second, ((E.field w "dead").has a.first).cond (txt "死") (txt "活")]

def shownSrc (w : Rule.View) := E.cond (empty (.field w "settledLoc")) (.field w "loc") (.field w "settledLoc")

def nameRow (dead : List V) (a z : String) : Coord × Coord :=
  (["角色",a],[z,if V.key "卡" a ∈ dead then "死" else "活"])

theorem shown_read {lib snap w prev env a z dead}
    (look : eval lib snap ModuleSupport.Origin.unitEnv (.field w "dead") = .ok (.many .seq cardT dead)) :
    eval lib snap (("实体",V.pair (.key "卡" a) (.key "区域" z))::("累计." ++ "实体",prev)::env)
      (shownBody w) = .ok (table [nameRow dead a z]) := by
  have h := fieldWith (env:=(("实体",V.pair (.key "卡" a) (.key "区域" z))::
    ("累计." ++ "实体",prev)::env)) look
  simp only [shownBody,History.cell,fields,List.foldr,E.one,E.pair,E.cat,E.empty,txt,E.key,v,text,
    E.first,E.second,E.has,eval.eq_1,eval.eq_2,eval.eq_4,eval.eq_5,eval.eq_6,h]
  by_cases d : V.key "卡" a ∈ dead <;>
    simp [need,List.lookup_cons,Bind.bind,Except.bind,Pure.pure,Except.pure,Unary.apply,
      Binary.apply,V.pack,arrange,table,cell,words,nameRow,List.contains_iff_mem,d] <;> repeat' constructor

theorem displayed_src {lib snap w} (avail : w ≠ Rule.View.past)
    (full : Covers Round.program.schema (side snap w)) :
    eval lib (Rule.Source.view snap) ModuleSupport.Origin.unitEnv (shownSrc w) =
      .ok (.many .seq locT (shown (side snap w))) ∧ Elements (shown (side snap w)) locT := by
  obtain ⟨_,l,typedL⟩ := full "loc" _ rfl
  obtain ⟨_,r,typedR⟩ := full "settledLoc" _ rfl
  obtain ⟨xs,rfl,knownL⟩ := typed_many typedL
  obtain ⟨ys,rfl,knownR⟩ := typed_many typedR
  have read := panel_field avail
    (show grant Round.program.schema 310 w "loc" = some (seqT locT) by
      cases w <;> first | contradiction | decide +kernel) l lib
  have frozen := panel_field avail
    (show grant Round.program.schema 310 w "settledLoc" = some (seqT locT) by
      cases w <;> first | contradiction | decide +kernel) r lib
  simp only [shown,Invariant.items,l,r]
  cases ys with
  | nil =>
    have test : eval lib (Rule.Source.view snap) ModuleSupport.Origin.unitEnv
        (empty (.field w "settledLoc")) = .ok (.b true) := by
      simp [empty,E.eq,E.size,E.n,eval.eq_1,eval.eq_4,eval.eq_5,frozen,
        Bind.bind,Except.bind,Pure.pure,Except.pure,Unary.apply,Binary.apply]
    rw [shownSrc,Death.eval_cond test,if_pos rfl]
    exact ⟨read,knownL⟩
  | cons y ys =>
    have test : eval lib (Rule.Source.view snap) ModuleSupport.Origin.unitEnv
        (empty (.field w "settledLoc")) = .ok (.b false) := by
      simp [empty,E.eq,E.size,E.n,eval.eq_1,eval.eq_4,eval.eq_5,frozen,
        Bind.bind,Except.bind,Pure.pure,Except.pure,Unary.apply,Binary.apply]
    rw [shownSrc,Death.eval_cond test,if_neg (by decide : false ≠ true)]
    exact ⟨frozen,knownR⟩

def ShownAt (r : Row) (a z : String) := V.pair (.key "卡" a) (.key "区域" z) ∈ shown r

theorem location_cells {snap w xs} (avail : w ≠ Rule.View.past)
    (display : Display snap w xs) (full : Covers Round.program.schema (side snap w)) :
    ∀ (k u : Coord), k.head? = some "角色" →
      ((k,u) ∈ xs ↔ ∃ a z, ShownAt (side snap w) a z ∧
        (k,u) = nameRow (Invariant.items (side snap w) "dead") a z) := by
  obtain ⟨lib,out,evalPart,data⟩ := at_part display (location_part w)
  change eval lib (Rule.Source.view snap) ModuleSupport.Origin.unitEnv
    (flat "实体" (shownSrc w) History.rowT (shownBody w)) = .ok out at evalPart
  obtain ⟨rhs,members⟩ := displayed_src (lib:=lib) avail full
  obtain ⟨_,rd,typed⟩ := full "dead" _ rfl
  obtain ⟨ys,rfl,_⟩ := typed_many typed
  have dead := panel_field avail
    (show grant Round.program.schema 310 w "dead" = some (seqT cardT) by
      cases w <;> first | contradiction | decide +kernel) rd lib
  intro k u header
  rw [data _ _ header,Invariant.items,rd]
  constructor
  · intro hit
    obtain ⟨_,_,prev,_,query,member,part,result⟩ := Rule.Ledger.Power.flat_member evalPart hit
    rw [rhs] at query
    cases query
    obtain ⟨_,_,_,eq,h⟩ := member
    cases eq
    obtain ⟨_,_,rfl,a,z⟩ := typed_pair (members _ h)
    obtain ⟨_,rfl⟩ := typed_key a
    obtain ⟨_,rfl⟩ := typed_key z
    rw [shown_read dead] at part
    cases part
    exact ⟨_,_,h,cell_one.mp result⟩
  · rintro ⟨a,z,mem,same⟩
    refine flat_has evalPart rhs ?_ mem
    intro prev next row
    rw [shown_read dead] at row
    cases row
    exact cell_one.mpr same

end Joint.Plot
