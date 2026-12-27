import Rules.ProgressWitness
namespace Rule.Progress
open Casting Deal Deal.Evidence Rule.Space Rule.Space.Cost Rule.Space.Safety

def exclusions := ["LL.R10","LL.R11","LL.R8"]
def mainAllowed : V → Bool
  | .pair _ (.pair (.key _ id) (.pair (.b main) _)) => !main || !exclusions.contains id
  | _ => false

def crowd := ["HSA.E5","HSA.E6","HSA.E7","HSA.E9"]
def individual : V → Bool
  | .pair (.key _ name) (.pair (.key _ id) _) => name != "LL" || !crowd.contains id
  | _ => false

def items : V → List V
  | .many _ _ xs => xs
  | _ => []

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1200000 in
theorem observed : (items Constants.rules).all mainAllowed = true ∧
    (items Constants.incidents).all individual = true := by decide +kernel

def candidates := after checks "F2.选择"
def incidentsAt := after checks "F2.日历"

theorem selection_link : Linked candidates "F1.规则" "_单位"
    (inScope Constants.rules Constants.ruleRowT) := ⟨_,_,rfl,rfl,rfl⟩
theorem incidents_link : Linked incidentsAt "F1.事件" "_单位"
    (inScope Constants.incidents Constants.incidentT) := ⟨_,_,rfl,rfl,rfl⟩
theorem names_link : Linked incidentsAt "F1.A" "_单位"
    (collect "制作卡" roster cardT (v "制作卡").first) := ⟨_,_,rfl,rfl,rfl⟩

theorem presented {lib s env src t x out} (run : eval lib s env (inScope src t) = .ok out)
    (mem : Has x out) :
    x ∈ items src ∧ ∃ prev, eval lib s (("目录项",x)::("累计.目录项",prev)::env)
      ((v "目录项").first.eq (f "m")) = .ok (.b true) := by
  obtain ⟨_,_,_,input,hx,valid⟩ := keep_witness run mem
  rw [eval.eq_1] at input
  cases input
  exact ⟨hx,_,valid⟩

theorem equal_values {lib s env a b} (h : eval lib s env (a.eq b) = .ok (.b true)) :
    ∃ v, eval lib s env a = .ok v ∧ eval lib s env b = .ok v := by
  rw [E.eq,eval.eq_5] at h
  obtain ⟨u,first,r⟩ := ok_bind h
  obtain ⟨w,second,eq⟩ := ok_bind r
  simp only [Binary.apply,Except.ok.injEq,V.b.injEq,beq_iff_eq] at eq
  subst w
  exact ⟨_,first,second⟩

theorem main_rule {r y} (valid : Valid r)
    (lookup : (validView r).now.lookup "y" = some y) :
    ∀ id ∈ exclusions, y ≠ .key "规则" id := by
  have ok := (mandatory_checks valid).1
  unfold selectionOK at ok
  have test := checked_each ok _ (List.mem_iff_getElem?.mpr ⟨2,rfl⟩)
  obtain ⟨_,_,a,prev,table,mem,good⟩ := any_witness test
  change eval candidates _ _ (expr "F1.规则") = _ at table
  rw [unit_call selection_link] at table
  have val := (presented table (x := a) ⟨_,_,_,rfl,mem⟩).1
  have validRow := List.all_eq_true.mp observed.1 _ val
  unfold mainAllowed at validRow
  split at validRow
  · rename_i x sort key flag extra eq
    obtain ⟨isMain,same⟩ := checked_both good
    obtain ⟨value,row,eq⟩ := equal_values same
    rw [field_now lookup] at eq
    simp only [isY,ruleId,v,E.first,E.second,eval.eq_2,eval.eq_4,List.lookup_cons,
      beq_self_eq_true,need,Unary.apply,Bind.bind,Except.bind,Except.ok.injEq,V.b.injEq] at isMain row
    cases eq
    cases row
    subst extra
    simp at validRow
    intro id member same
    cases same
    exact validRow member
  · contradiction

theorem width_rule {r xs} (valid : Valid r)
    (lookup : (validView r).now.lookup "x" = some (.many .seq ruleT xs)) :
    xs.length ≤ 2 := by
  have ok := (mandatory_checks valid).1
  unfold selectionOK at ok
  have test := checked_each ok _ (List.mem_iff_getElem?.mpr ⟨0,rfl⟩)
  obtain ⟨value,left,right⟩ := equal_values test
  simp only [E.size,eval.eq_4,field_now lookup,Bind.bind,Except.bind,Unary.apply] at left
  cases left
  obtain ⟨b,h⟩ := cond_bit right
  rw [Death.eval_cond h] at right
  cases b <;> simp [E.n,eval.eq_1,Pure.pure,Except.pure] at right <;> omega

def SomeHero (xs : List V) :=
  ¬(V.key "规则" "LL.R10" ∈ xs ∧ V.key "规则" "LL.R11" ∈ xs ∧ V.key "规则" "LL.R8" ∈ xs)

theorem survivors {r y xs} (valid : Valid r)
    (hy : (validView r).now.lookup "y" = some y)
    (hx : (validView r).now.lookup "x" = some (.many .seq ruleT xs)) :
    SomeHero (y::xs) := by
  have one := main_rule valid hy "LL.R10" (by decide)
  have two := main_rule valid hy "LL.R11" (by decide)
  have three := main_rule valid hy "LL.R8" (by decide)
  intro h
  have len := width_rule valid hx
  let names := exclusions.map (V.key "规则")
  have sub : names ⊆ xs := by
    simp only [List.mem_cons,Ne.symm one,Ne.symm two,Ne.symm three,false_or] at h
    intro x mem
    simp [names,exclusions] at mem
    rcases mem with rfl|rfl|rfl
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  have a := sub (a := .key "规则" "LL.R10") (by simp [names,exclusions])
  have b := sub (a := .key "规则" "LL.R11") (by simp [names,exclusions])
  have c := sub (a := .key "规则" "LL.R8") (by simp [names,exclusions])
  match xs with
  | [] => contradiction
  | [u] =>
    rw [List.mem_singleton] at a b
    exact (by decide : "LL.R10" ≠ "LL.R11") (V.key.inj (a.trans b.symm)).2
  | [u,v] =>
    simp only [List.mem_cons,List.not_mem_nil,or_false] at a b c
    rcases a with rfl|rfl <;> simp at b c
    all_goals exact (by decide : "LL.R11" ≠ "LL.R8") (V.key.inj (b.trans c.symm)).2
  | _::_::_::_ => simp at len

end Rule.Progress
