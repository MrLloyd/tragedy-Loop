import Inverse.RecoverPlanParams

/-! F2 合法制作到首盘规则方案。无需假设原文已经按生成器顺序书写，
    不以计划枚举成功、目录无重复或存在等价代表为前提。 -/
namespace Inverse.RecoverPlan
open Rule Casting Rule.Progress Rule.Space.Safety Rule.Deal.Evidence
open PlanCoverage CastingPlan

set_option maxRecDepth 7000
set_option maxHeartbeats 1100000

variable {r : Row} {m y : String} {x : List String} {b : Option Nat} {a z : Option String}
  {rs : List (String × Bool)} {ids given : List String} {ss : List Slot}

/-- 在制作原行和 F2 的授权输入之间恢复同一组选择。 -/
theorem Fields.raw (h : Fields r m y x b a z) :
    r.lookup "m" = some (.key "模组" m) ∧
    r.lookup "y" = some (.key "规则" y) ∧
    r.lookup "x" = some (.many .seq ruleT (x.map (V.key "规则"))) ∧
    r.lookup "extra.b" = some (optV .nat V.n b) ∧
    r.lookup "extra.added" = some (optV roleT (V.key "身份") a) ∧
    r.lookup "extra.y2" = some (optV ruleT (V.key "规则") z) := by
  have same (k : String) (t : Ty) (ok : grant Casting.schema 0 .now k = some t) :
      r.lookup k = (validView r).now.lookup k := (visible_lookup ok r).symm
  exact ⟨(same "m" scopeT rfl).trans h.modKey,
    (same "y" ruleT rfl).trans h.mainKey,(same "x" (seqT ruleT) rfl).trans h.order,
    (same "extra.b" (.opt .nat) rfl).trans h.amount,
    (same "extra.added" (.opt roleT) rfl).trans h.addition,
    (same "extra.y2" (.opt ruleT) rfl).trans h.alternate⟩

/-- F2.获配 绑定的正是下游计划解码的带来源原槽表。 -/
theorem allocation_slots (t : Decoded r slots slotT readSlot ss) :
    ∃ raw, eval (after checks "F2.获配") (validView r) locals slots =
      .ok (.many .seq slotT raw) ∧ Elements raw slotT ∧ raw.mapM readSlot = .ok ss := by
  obtain ⟨raw,ev,hg,hm⟩ := t
  refine ⟨raw,?_,hg,hm⟩
  rw [← ev]
  simp only [slots,eval.eq_9,E.b,eval.eq_1]; rfl

/-- 原制作给定规则有序列及附参后，用正式表达恢复的槽表与自带身份
    在生成器的精简字段上也得到完全相同的值。 -/
theorem candidate_eligible (valid : Valid r) (h : Fields r m y x b a z)
    (t : Tables r rs ids given ss) :
    Eligible m (candidate m y x b a z ss ids given) := by
  obtain ⟨er,ei,eg,es⟩ := tables_eq h
  exact ⟨rs,table_of_decoded t.ruleTable er,ids,table_of_decoded t.identityTable ei,
    y,main_mem valid h t.ruleTable,x,ordered valid h t.ruleTable,b,count valid h,
    given,table_of_decoded t.suppliedTable eg,a,addition valid h t.suppliedTable,
    ss,table_of_decoded t.slotTable es,z,alternate valid h t.ruleTable,rfl⟩

/-- 见证同时保留原行的字段、求值及解码，供身份分配与规范化继续使用。 -/
def FromRow (r : Row) (m : String) (p : Plan) : Prop :=
  ∃ y x b a z rs ids given ss, Fields r m y x b a z ∧ Tables r rs ids given ss ∧
    p = candidate m y x b a z ss ids given

theorem recover (valid : Valid r) :
    ∃ m, r.lookup "m" = some (.key "模组" m) ∧ ∃ p, FromRow r m p ∧ Eligible m p := by
  obtain ⟨m,y,x,b,a,z,h⟩ := fields valid
  obtain ⟨rs,ids,given,ss,t⟩ := tables valid
  exact ⟨m,h.raw.1,_,⟨y,x,b,a,z,rs,ids,given,ss,h,t,rfl⟩,candidate_eligible valid h t⟩

theorem eligible (valid : Valid r) (hm : r.lookup "m" = some (.key "模组" m)) :
    ∃ p, FromRow r m p ∧ Eligible m p := by
  obtain ⟨m',hm',res⟩ := recover valid
  rw [hm] at hm'
  cases hm'
  exact res

/-- 接入优化过的实际计划表，不需要目录无重复假设。 -/
theorem in_plans {ps} (valid : Valid r) (hm : r.lookup "m" = some (.key "模组" m))
    (ok : plans m = .ok ps) : ∃ p ∈ ps, FromRow r m p := by
  obtain ⟨p,rep,allowed⟩ := eligible valid hm
  exact ⟨p,PlanCoverage.complete ok allowed,rep⟩

end Inverse.RecoverPlan
