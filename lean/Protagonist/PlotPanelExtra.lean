import Protagonist.PlotPanelLoc

/-! 附着只忽略库存。按原表同位计数再转十进制，给出正量与该位确有附着的双向对应。
    领地为可选格，未设时无行。 -/
namespace Joint.Plot
open Rule Rule.Casting Rule.Deal Rule.Deal.Evidence Rule.Space.Cost Rule.Space.Safety Rule.Machine
open Joint.ModuleSupport.Delta
set_option maxRecDepth 25000
set_option maxHeartbeats 2600000

def extraSource (w : Rule.View) :=
  keep "附位" (Casting.unique (.field w "attached")) placeT (neg (v "附位") (pos "库存"))

def extraBody (w : Rule.View) :=
  History.cell [txt "附着", text (v "附")] [text (E.bin .count (.field w "attached") (v "附"))]

def extraRow (all : List V) (a : String) : Coord × Coord :=
  (["附着",a],[toString (all.count (V.key "位置" a))])

theorem extra_read {lib snap w prev env a all}
    (look : eval lib snap ModuleSupport.Origin.unitEnv (.field w "attached") =
      .ok (.many .seq placeT all)) :
    eval lib snap (("附",V.key "位置" a)::("累计." ++ "附",prev)::env)
      (extraBody w) = .ok (table [extraRow all a]) := by
  have h := fieldWith (env:=(("附",V.key "位置" a)::("累计." ++ "附",prev)::env)) look
  simp only [extraBody,History.cell,fields,List.foldr,E.one,E.pair,E.cat,E.empty,txt,E.key,v,text,
    eval.eq_1,eval.eq_2,eval.eq_4,eval.eq_5,h]
  simp [need,List.lookup_cons,Bind.bind,Except.bind,Pure.pure,Except.pure,Unary.apply,
      Binary.apply,V.pack,arrange,table,cell,words,extraRow] <;> repeat' constructor

theorem extra_mem {lib snap w all out}
    (look : eval lib snap ModuleSupport.Origin.unitEnv (.field w "attached") =
      .ok (.many .seq placeT all))
    (run : eval lib snap ModuleSupport.Origin.unitEnv (extraSource w) = .ok out) (p : V) :
    Has p out ↔ p ∈ all ∧ p ≠ .key "位置" "库存" := by
  have full : eval lib snap ModuleSupport.Origin.unitEnv (Casting.unique (.field w "attached")) =
      .ok (.many .seq placeT (arrange .set
        (fun a b => decide ((Lean.toJson a).compress ≤ (Lean.toJson b).compress)) all)) := by
    rw [Casting.unique,eval.eq_4,eval.eq_4,look]
    rfl
  constructor
  · intro m
    obtain ⟨_,_,input,h,test⟩ := Agree.kept run m
    rw [full] at input
    cases input
    obtain ⟨_,_,_,eq,hit⟩ := h
    cases eq
    refine ⟨by simpa [arrange] using hit,?_⟩
    intro isStock
    subst p
    simp [neg,no,E.eq,v,pos,E.key,eval,List.lookup_cons,need,Bind.bind,Except.bind,
      Pure.pure,Except.pure,Binary.apply,Unary.apply] at test
  · rintro ⟨member,away⟩
    refine flat_has run full (item:=p) ?_ (by simpa [arrange] using member)
    intro prev next check
    have active : eval lib snap (("附位",p)::("累计." ++ "附位",prev)::ModuleSupport.Origin.unitEnv)
        (neg (v "附位") (pos "库存")) = .ok (.b true) := by
      simp [neg,no,E.eq,v,pos,E.key,eval,List.lookup_cons,need,Bind.bind,Except.bind,
        Pure.pure,Except.pure,Binary.apply,Unary.apply,away]
    rw [Death.eval_cond active,if_pos rfl,E.one,eval.eq_4,v,eval.eq_2] at check
    cases check
    exact ⟨_,_,_,rfl,List.mem_singleton.mpr rfl⟩

theorem extra_cells {snap w xs} (avail : w ≠ Rule.View.past)
    (display : Display snap w xs) (full : Covers Round.program.schema (side snap w)) :
    let attached := Invariant.items (side snap w) "attached"
    ∀ (k u : Coord), k.head? = some "附着" →
      ((k,u) ∈ xs ↔ ∃ a, V.key "位置" a ∈ attached ∧ a ≠ "库存" ∧ (k,u) = extraRow attached a) := by
  obtain ⟨lib,out,evalPart,data⟩ := at_part display (attached_part w)
  change eval lib (Rule.Source.view snap) ModuleSupport.Origin.unitEnv
    (flat "附" (extraSource w) History.rowT (extraBody w)) = .ok out at evalPart
  obtain ⟨_,rd,typed⟩ := full "attached" _ rfl
  obtain ⟨ys,rfl,listed⟩ := typed_many typed
  have extra := panel_field avail
    (show grant Round.program.schema 310 w "attached" = some (seqT placeT) by
      cases w <;> first | contradiction | decide +kernel) rd lib
  intro attached k u header
  have all : attached = ys := by unfold attached; rw [Invariant.items,rd]
  rw [data _ _ header,all]
  constructor
  · intro hit
    obtain ⟨_,_,prev,_,query,member,part,result⟩ := Rule.Ledger.Power.flat_member evalPart hit
    obtain ⟨m,no⟩ := (extra_mem extra query _).mp member
    obtain ⟨a,rfl⟩ := typed_key (listed _ m)
    rw [extra_read extra] at part
    cases part
    exact ⟨a,m,fun e => no (congrArg (V.key "位置") e),cell_one.mp result⟩
  · rintro ⟨a,mem,fresh,same⟩
    obtain ⟨_,_,_,q,_,_⟩ := flat_trace evalPart
    obtain ⟨_,_,_,eq,m⟩ := (extra_mem extra q (.key "位置" a)).mpr
      ⟨mem,fun e => fresh (V.key.inj e).2⟩
    cases eq
    refine flat_has evalPart q ?_ m
    intro prev next row
    rw [extra_read extra] at row
    cases row
    exact cell_one.mpr same

theorem area_cells {snap w xs} (avail : w ≠ Rule.View.past)
    (display : Display snap w xs) (full : Covers Round.program.schema (side snap w)) :
    ∀ (k u : Coord), k.head? = some "领地" →
      ((k,u) ∈ xs ↔ ∃ z, (side snap w).lookup "territory" = some (.just (.key "区域" z)) ∧
        (k,u) = (["领地"],[z])) := by
  obtain ⟨lib,out,evalPart,data⟩ := at_part display (territory_part w)
  change eval lib (Rule.Source.view snap) ModuleSupport.Origin.unitEnv
    (History.whenSome "领地" (.field w "territory") (area "医院")) = .ok out at evalPart
  obtain ⟨_,rd,typed⟩ := full "territory" _ rfl
  have look := panel_field avail
    (show grant Round.program.schema 310 w "territory" = some (.opt areaT) by
      cases w <;> first | contradiction | decide +kernel) rd lib
  intro k u header
  rw [data _ _ header,rd]
  rcases typed_opt typed with rfl|⟨_,rfl,t⟩
  · rw [History.whenSome,eval.eq_6,present,eval.eq_4,look] at evalPart
    have nil : out = .many .seq History.rowT [] := by
      have r : eval lib (Rule.Source.view snap) ModuleSupport.Origin.unitEnv
          (.empty .seq History.rowT) = .ok out := evalPart
      rw [E.empty,eval.eq_1] at r; cases r;rfl
    rw [nil]
    constructor
    · rintro ⟨_,_,_,eq,mem⟩
      cases eq;contradiction
    · rintro ⟨_,eq,_⟩
      cases eq
  · obtain ⟨z,rfl⟩ := typed_key t
    rw [History.whenSome,eval.eq_6,present,eval.eq_4,look] at evalPart
    have r : eval lib (Rule.Source.view snap) ModuleSupport.Origin.unitEnv
        (History.cell [txt "领地"] [text (Casting.get (.field w "territory") (area "医院"))]) =
      .ok out := evalPart
    have h : eval lib (Rule.Source.view snap) ModuleSupport.Origin.unitEnv
        (text (Casting.get (.field w "territory") (area "医院"))) = .ok (.key "文本" z) := by
      rw [text,eval.eq_4,Casting.get,eval.eq_5,look,area,E.key,eval.eq_1]
      rfl
    rw [text_cell _ h] at r
    cases r
    simp [cell_one]

end Joint.Plot
