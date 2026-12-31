import Protagonist.ModuleEndResult
import Protagonist.ModuleRoundCourse

/-! WM.R11 采用 F2.附参中经同一模组规则表验证的另主线。
    条件成立时必须存在 y₂，既没有默认第一主线，也没有借用其他表。 -/
namespace Joint.ModuleSupport.Delta
open Rule Rule.Machine Rule.Space.Cost Rule.Space.Safety Rule.Progress Rule.Deal.Evidence
  Rule.Deal Rule.Casting SlotRelation CastStage Real Origin Origins
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

variable {a : String} {root u : State} {e : Section}
  {q : Query} {r : Seed} {g : Input} {d : Digits} {cap i : Nat}
  {env : Row} {raw : V} {old : List Message}


def alternativeLib := after Progress.checks "F2.附参"

theorem alternative_link : Linked alternativeLib "F1.规则" "_单位"
    (inScope Constants.rules Constants.ruleRowT) := ⟨_,_,rfl,rfl,rfl⟩

theorem owns_value {lib : Library} {snap : Snapshot} {xs : List String}
    (field : snap.now.lookup "x" = some (.many .seq ruleT (xs.map (V.key "规则"))))
    (key : String) : eval lib snap env (owns key) = .ok (.b (xs.contains key)) := by
  rw [owns,E.has,eval.eq_5,field_now field,rule,E.key,eval.eq_1]
  simp only [Binary.apply,Bind.bind,Except.bind,Pure.pure,Except.pure,Except.ok.injEq,V.b.injEq]
  apply Bool.eq_iff_iff.mpr
  simp

theorem alternate_given (dec : Decoded r g cap i d) (init : Start q (d.json r g) root)
    (ownsAlt : "WM.R11" ∈ g.p.x) : ∃ k, g.p.y2 = some k ∧ RuleSide r.m k true := by
  have checked := checked_test (k := "F2.附参") (f := "附参") (x := paramsOK) (cast dec init).legal
    (List.mem_iff_getElem?.mpr ⟨8,rfl⟩) ⟨_,_,rfl,rfl,rfl⟩
  let snap := validView (CastWire.expected r g d)
  have lookup : snap.now.lookup "extra.y2" = some (CastWire.vKey "规则" g.p.y2) :=
    (visible_lookup (show grant Casting.schema 0 .now "extra.y2" = some (.opt ruleT)
      by decide +kernel) _).trans rfl
  have fields : snap.now.lookup "x" = some (.many .seq ruleT (g.p.x.map (V.key "规则"))) :=
    (visible_lookup (show grant Casting.schema 0 .now "x" = some (seqT ruleT)
      by decide +kernel) _).trans rfl
  have main : snap.now.lookup "y" = some (.key "规则" g.p.y) :=
    (visible_lookup (show grant Casting.schema 0 .now "y" = some ruleT by decide +kernel) _).trans rfl
  have mode : snap.now.lookup "m" = some (.key "模组" r.m) :=
    (visible_lookup (show grant Casting.schema 0 .now "m" = some scopeT by decide +kernel) _).trans rfl
  have extraRead (lib env) : eval lib snap env (ex "y2") = .ok (CastWire.vKey "规则" g.p.y2) := field_now lookup
  unfold paramsOK at checked
  have needed := checked_each (checked_both checked).1 _ (List.mem_iff_getElem?.mpr ⟨6,rfl⟩)
  have ok := checked_each checked _ (List.mem_iff_getElem?.mpr ⟨5,rfl⟩)
  change eval alternativeLib snap unitEnv ((owns "WM.R11").eq (present (ex "y2"))) = _ at needed
  obtain ⟨_,own,has⟩ := equal_values needed
  rw [owns_value fields,List.contains_iff_mem.mpr ownsAlt] at own
  cases own
  cases eq : g.p.y2 with
  | none =>
    rw [eq] at lookup
    rw [present,eval.eq_4,extraRead,eq] at has
    cases has
  | some k =>
    rw [eq] at lookup
    refine ⟨k,rfl,?_⟩
    change eval alternativeLib snap unitEnv (hasValue "y2" _) = _ at ok
    rw [hasValue,imp,Death.eval_cond has,if_pos rfl] at ok
    have choose := checked_each ok _ (List.mem_iff_getElem?.mpr ⟨2,rfl⟩)
    obtain ⟨_,_,row,prev,table,mem,good⟩ := any_witness choose
    change eval alternativeLib _ _ (expr "F1.规则") = _ at table
    rw [unit_call alternative_link] at table
    obtain ⟨id,b,data,rfl,valid⟩ := rule_found table (x := row) ⟨_,_,_,rfl,mem⟩ mode
    obtain ⟨isMain,same⟩ := checked_both good
    obtain ⟨_,name,read⟩ := equal_values same
    rw [Casting.get,Death.eval_at_bin _ (extraRead _ _) (field_now main),eq] at read
    cases read
    simp only [isY,ruleId,v,E.first,E.second,eval.eq_2,eval.eq_4,List.lookup_cons,
      beq_self_eq_true,need,Unary.apply,Bind.bind,Except.bind,Except.ok.injEq,V.b.injEq,
      V.key.injEq,true_and] at isMain name
    subst b id
    exact valid

end Joint.ModuleSupport.Delta
