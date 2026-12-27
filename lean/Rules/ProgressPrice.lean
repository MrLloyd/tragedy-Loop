import Rules.ProgressReceipt
namespace Rule.Progress
open Casting Deal Deal.Evidence Rule.Space Rule.Space.Cost Rule.Space.Safety Machine

def byPerson := let a := v "操作者"; let z := v "发动区"
  Round.powers "发动区" (Dusk.origins a)
    (.cond Round.five (Round.everyTarget a z) (Round.ninthTarget a z))

def byRule := let k := v "发动条文"
  E.cond Round.five (Round.disposable k) (Round.lastRule k)

def forCorpse := Round.enabled (no Round.five) Round.zombiePowers

theorem table_parts : Round.powersTable =
    E.cat forCorpse ((Round.powers "发动条文" selected byRule).cat
      ((Round.powers "操作者" live byPerson).cat Round.noneAct)) := rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
theorem permits :
    inspectRows (text (v "操作者")) byPerson [] = true ∧
    inspectRows (text (v "发动条文")) byRule [] = true ∧
    inspectRows (txt "丧尸") forCorpse [] = true := by decide +kernel

def textOf (x : V) : V :=
  match Unary.apply .text x with | .ok y => y | .error _ => .null Casting.textT

def issuers (r : Row) :=
  V.key "文本" "丧尸" :: (Invariant.entities r ++ (r.lookup "y").toList ++
    Invariant.items r "x").map textOf

theorem issuers_unchanged {s t l} (edge : step Round.program s l = .ok t) :
    issuers t.now = issuers s.now := by
  have x := Invariant.write_locked (p := Round.program)
    (Invariant.no_config_write _ _ "x" (by decide)) edge
  have y := Invariant.write_locked (p := Round.program)
    (Invariant.no_config_write _ _ "y" (by decide)) edge
  have a := Invariant.write_locked (p := Round.program)
    (Invariant.no_config_write _ _ "roster" (by decide)) edge
  simp only [issuers,Invariant.entities,Invariant.names,Invariant.items,x,y,a]

theorem selected_text {lib s env u x}
    (run : eval lib s env selected = .ok u) (seen : Has x u) :
    textOf x ∈ issuers s.now := by
  apply List.mem_cons_of_mem
  apply List.mem_map_of_mem
  rcases Agree.from_cat run seen with ⟨_,a,m⟩|⟨_,b,m⟩
  · have hit := Agree.one_run a m
    rw [f,eval.eq_3,readAt] at hit
    exact List.mem_append_left _ (List.mem_append_right _ (by rw [need_hit hit]; simp))
  · obtain ⟨_,_,_,rfl,present⟩ := m
    rw [f,eval.eq_3,readAt] at b
    apply List.mem_append_right
    rw [Invariant.items,need_hit b]
    exact present

def actLib := Round.program.library.drop 3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
theorem live_link : Linked actLib "G5.生者" "_单位" liveExpr := ⟨_,_,rfl,rfl,rfl⟩

theorem living_text {s env u x}
    (safe : ∀ a ∈ Invariant.located s.now, a ∈ Invariant.entities s.now)
    (run : eval actLib s env live = .ok u) (seen : Has x u) :
    textOf x ∈ issuers s.now := by
  rw [live,unit_call live_link] at run
  obtain ⟨_,_,_,src,here,_⟩ := keep_witness run seen
  obtain ⟨_,_,_,positions,eq,_,back⟩ := flat_trace src
  cases eq
  obtain ⟨item,member,_,⟨_,_,_,entry⟩,m⟩ := back _ here
  have first := Agree.one_run entry (show Has x _ from ⟨_,_,_,rfl,m⟩)
  rw [E.first,eval.eq_4] at first
  obtain ⟨_,who,v⟩ := ok_bind first
  simp [Casting.v,eval.eq_2,List.lookup_cons,need] at who
  cases who
  cases item <;> try contradiction
  cases v
  rw [f,eval.eq_3,readAt] at positions
  apply List.mem_cons_of_mem
  apply List.mem_map_of_mem
  apply List.mem_append_left
  apply List.mem_append_left
  apply safe
  rw [Invariant.located,Invariant.items,need_hit positions]
  exact List.mem_map.mpr ⟨_,member,rfl⟩

theorem user_rows {s env input body i u x}
    (clean : CleanScope (text (v i)) = true)
    (price : inspectRows (text (v i)) body [] = true)
    (source : ∀ u x, eval actLib s env input = .ok u → Has x u → textOf x ∈ issuers s.now)
    (run : eval actLib s env (Round.powers i input body) = .ok u) (seen : Has x u) :
    NewRow s (issuers s.now) x := by
  obtain ⟨_,_,_,src,r,_,back⟩ := flat_trace run
  obtain ⟨_,_,_,eq,m⟩ := seen
  rw [r] at eq
  cases eq
  obtain ⟨who,hx,_,⟨_,_,_,action⟩,hit⟩ := back _ m
  have valid := source _ who src ⟨_,_,_,rfl,hx⟩
  refine inspect_rows clean ?_ (by intro k h; cases h) price action ⟨_,_,_,rfl,hit⟩
  intro label value
  simp [text,v,eval.eq_4,eval.eq_2,List.lookup_cons,need,Bind.bind,Except.bind] at value
  simpa only [textOf,value] using valid

theorem powers_finite {s env u x}
    (safe : ∀ a ∈ Invariant.located s.now, a ∈ Invariant.entities s.now)
    (run : eval actLib s env Round.powersTable = .ok u) (seen : Has x u) :
    NewRow s (issuers s.now) x := by
  rw [table_parts] at run
  rcases Agree.from_cat run seen with ⟨_,a,m⟩|⟨_,b,h⟩
  · refine inspect_rows (by decide : CleanScope (txt "丧尸") = true) ?_ (by intro k h; cases h)
      permits.2.2 a m
    intro person value
    rw [txt,E.key,eval.eq_1] at value
    cases value
    exact List.mem_cons_self ..
  rcases Agree.from_cat b h with ⟨_,c,m⟩|⟨_,d,h⟩
  · exact user_rows (by decide) permits.2.1 (fun _ _ => selected_text) c m
  rcases Agree.from_cat d h with ⟨_,e,m⟩|⟨_,f,h⟩
  · exact user_rows (by decide) permits.1 (fun _ _ => living_text safe) e m
  rw [Round.noneAct,E.empty,eval.eq_1] at f
  cases f
  obtain ⟨_,_,_,eq,m⟩ := h
  cases eq
  contradiction

end Rule.Progress
