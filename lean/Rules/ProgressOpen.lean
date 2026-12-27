import Rules.ProgressRows
import Rules.ProgressReady

namespace Rule.Progress
open Casting Deal Deal.Evidence Rule.Space Rule.Space.Cost Rule.Space.Safety Machine

def rows (key : String) := Round.program.nodes.filter (·.key == key)
def row (key : String) (i : Nat) := ((rows key)[i]?).getD (Flow.std "" 0 [] Flow.silent [])

theorem listed {k s n} (eq : n.key = k) (on : Active Round.program s n) : n ∈ rows k :=
  List.mem_filter.mpr ⟨on.1,beq_iff_eq.mpr eq⟩

theorem guard_value {p n s layout env g out} (checked : Checked p n layout)
    (full : Complete p.schema (snapshot s)) (fit : Fits env layout)
    (mem : (g,out) ∈ n.effect.exits) :
    ∃ b, eval p.library (restrict p.schema n.point (snapshot s)) env g = .ok (.b b) := by
  obtain ⟨_,value,t⟩ := checked_eval checked full fit (checked.exits.2 g out mem).1
  obtain ⟨b,rfl⟩ := typed_bit t
  exact ⟨b,value⟩

theorem first_three {p s n g h a b c} (verified : verify p = .ok ())
    (full : Complete p.schema (snapshot s)) (mem : n ∈ p.nodes)
    (routes : n.effect.exits =
      [(g,.push a),(both (no g) h,.push b),(both (no g) (no h),.push c)]) :
    Connections p s n := by
  obtain ⟨_,checked⟩ := verify_checked verified mem
  apply connect checked full
  intro env fit
  obtain ⟨x,hx⟩ := guard_value checked full fit
    (g := g) (out := .push a) (by rw [routes]; simp)
  obtain ⟨y,hy⟩ := guard_value checked full fit
    (g := both (no g) h) (out := .push b) (by rw [routes]; simp)
  unfold ExitReady exits
  rw [routes]
  cases x
  · simp only [both,no,eval.eq_6,eval.eq_4,hx,Bind.bind,Except.bind,Unary.apply,
      Bool.not_false,if_true] at hy
    cases y <;>
      simp only [List.filter_cons,List.filter_nil,both,no,E.b,eval.eq_6,eval.eq_4,eval.eq_1,hx,hy,
        yes,Bind.bind,Except.bind,Unary.apply,Pure.pure,Except.pure,Bool.not_true,Bool.not_false,
        Bool.false_eq_true,if_true,if_false] <;> exact ⟨_,_,rfl,trivial⟩
  · simp only [List.filter_cons,List.filter_nil,both,no,E.b,eval.eq_6,eval.eq_4,eval.eq_1,hx,
        yes,Bind.bind,Except.bind,Unary.apply,Pure.pure,Except.pure,Bool.not_true,Bool.not_false,
        Bool.false_eq_true,if_true,if_false]
    exact ⟨_,_,rfl,trivial⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
theorem before {s} (verified : verify Round.program = .ok ())
    (full : Complete Round.program.schema (snapshot s)) (pc : s.pc = pcAt "轮前") :
    Safety.Progress Round.program s := by
  let n := row "轮前" 0
  have only : rows "轮前" = [n] := rfl
  apply by_node verified full pc (decided_single only rfl)
  · intro m eq on
    have member := listed eq on
    rw [only,List.mem_singleton] at member
    subst m
    exact usable_auto rfl
  · intro m eq on
    have member := listed eq on
    rw [only,List.mem_singleton] at member
    subst m
    exact first_three (g := Flow.hand) (h := Flow.needDraw) (a := .unit ⟨"手下初区",[]⟩)
      (b := .unit ⟨"字母",[]⟩) (c := .unit ⟨"商议",[]⟩) verified full on.1 rfl

theorem linkFinale {d : Formula} (verified : verify Round.program = .ok ())
    (mem : d ∈ Finale.library) : Linked Round.program.library d.key d.arg d.body := by
  have node := fixture (Round.placeAt "后手放置" "放置0" "3" (seat "J")) (List.mem_cons_self ..)
  exact registered verified node
    (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ mem)))

def labels := Finale.orders.map fun kv => V.key "文本" kv.1

theorem draw_labels (verified : verify Round.program = .ok ()) (s : Snapshot) :
    eval Round.program.library s [] (expr "LL.双射") = .ok (.many .seq Casting.textT labels) := by
  have link := linkFinale (d := pureDef "LL.双射" Finale.lettersT Finale.drawDomain)
    verified (List.mem_append_left _ (List.mem_append_left _
      (List.mem_iff_getElem?.mpr ⟨2,rfl⟩)))
  obtain ⟨rest,h⟩ := applied (s := s) (env := []) (x := .b true) link
    (a := .b true) (by rw [E.b,eval.eq_1]; rfl)
  change eval Round.program.library s [] (expr "LL.双射") =
    eval rest s [("_单位",.b true)] Finale.drawDomain at h
  rw [h]
  simp only [Finale.drawDomain,fieldsOf,collect,flat,Finale.orderRows,Finale.orders,labels,
    List.map_cons,List.map_nil,eval.eq_8,E.empty,eval.eq_1,Bind.bind,Except.bind,
    List.foldlM_cons,List.foldlM_nil,acc,v,E.cat,E.one,E.first,eval.eq_2,eval.eq_4,
    eval.eq_5,List.lookup_cons,need,Unary.apply,Binary.apply,Pure.pure,Except.pure,
    beq_self_eq_true,V.pack,arrange]
  rfl

theorem letters_exact : Finale.orders.map Prod.snd =
    injections 3 ["A","B","C"] := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
theorem draw_progress {s} (verified : verify Round.program = .ok ())
    (full : Complete Round.program.schema (snapshot s)) (pc : s.pc = pcAt "字母") :
    Safety.Progress Round.program s := by
  let n := row "字母" 0
  have only : rows "字母" = [n] := rfl
  apply by_node verified full pc (decided_single only rfl)
  · intro m eq on
    have member := listed eq on
    rw [only,List.mem_singleton] at member
    subst m
    apply usable_draw (x := expr "LL.双射") rfl
    intro t empty
    rw [draw_labels verified] at empty
    cases empty
  · intro m eq on
    have member := listed eq on
    rw [only,List.mem_singleton] at member
    subst m
    exact connect_next (b := .unit ⟨"商议",[]⟩) rfl

end Rule.Progress
