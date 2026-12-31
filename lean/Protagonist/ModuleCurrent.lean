import Protagonist.ModuleRealBoard

/-! G2 的当前身份与传播器读面逐项相等，包括尸体、病毒与异面覆盖。
    读取者在当前可见位置读结算完毕的 loc，冻结盘须另证读点一致。 -/
namespace Joint.ModuleSupport.Real
open Rule Rule.Machine Rule.Deal Rule.Deal.Evidence Rule.Space Rule.Space.Cost
  Rule.Space.Safety Rule.Progress SlotRelation CastStage
open Rule.Casting hiding card
set_option maxRecDepth 18500
set_option maxHeartbeats 1700000

variable {s : Seed} {g : Input} {d : Digits} {cap i : Nat} {a b : String}
  {q : Query} {root t : State} {snap : Snapshot}

open Rule.Death Delta
variable {p : Panel} {r : Row} {lib : Library} {env : Row}

theorem Board.owns (b : Board s g d r p snap) (ruleId : String) :
    eval lib snap env (Casting.owns ruleId) = .ok (.b (g.p.x.contains ruleId)) := by
  have tag : eval lib snap env (rule ruleId) = .ok (.key "规则" ruleId) := by rw [rule,E.key,eval.eq_1];rfl
  rw [Casting.owns,E.has,eval_at_bin _ (field_now b.extra) tag]
  simp only [Binary.apply,Except.ok.injEq,V.b.injEq]
  apply Bool.eq_iff_iff.mpr
  simp

theorem and_eval {x y u v}
    (a : eval lib snap env x = .ok (.b u)) (b : eval lib snap env y = .ok (.b v)) :
    eval lib snap env (both x y) = .ok (.b (u && v)) := by
  rw [both,eval_cond a]
  cases u <;> simp [b,E.b,eval.eq_1,Pure.pure,Except.pure]

theorem or_eval {x y u v}
    (a : eval lib snap env x = .ok (.b u)) (b : eval lib snap env y = .ok (.b v)) :
    eval lib snap env (either x y) = .ok (.b (u || v)) := by
  rw [either,eval_cond a]
  cases u <;> simp [b,E.b,eval.eq_1,Pure.pure,Except.pure]

theorem true_eval : eval lib snap env (.b true) = .ok (.b true) := by rw [E.b,eval.eq_1];rfl

def subject := v "当前对象"
def originalRole := v "未修正"

theorem same_role {k : String} (role : eval lib snap env originalRole = .ok (.key "身份" k))
    (z : String) : eval lib snap env (originalRole.eq (Casting.role z)) = .ok (.b (k == z)) := by
  have tag : eval lib snap env (Casting.role z) = .ok (.key "身份" z) := by rw [Casting.role,E.key,eval.eq_1]; rfl
  rw [E.eq,eval_at_bin _ role tag]
  simp only [Binary.apply,Except.ok.injEq,V.b.injEq]
  apply Bool.eq_iff_iff.mpr
  simp

theorem among {k : String} (role : eval lib snap env originalRole = .ok (.key "身份" k))
    (xs : List String) :
    eval lib snap env ((klist "身份" xs).has originalRole) = .ok (.b (xs.contains k)) := by
  have tag : eval lib snap env (klist "身份" xs) = .ok (.many .seq roleT (xs.map (V.key "身份"))) := by
    rw [klist,eval.eq_1];rfl
  rw [E.has,eval_at_bin _ tag role]
  simp only [Binary.apply,Except.ok.injEq,V.b.injEq]
  apply Bool.eq_iff_iff.mpr
  simp

theorem enough {x n} (arg : eval lib snap env x = .ok (.n n)) (k : Nat) :
    eval lib snap env (Casting.le (.n k) x) = .ok (.b (decide (k ≤ n))) := by
  have e : eval lib snap env (.n k) = .ok (.n k) := by rw [E.n,eval.eq_1];rfl
  exact eval_at_bin .le e arg

theorem Board.current (b : Board s g d r p snap) {x : E} (mem : host a ∈ g.names)
    (valid : a ∈ characterNames) (arg : eval lib snap env x = .ok (.key "卡" a)) :
    eval lib snap env (Deal.current x) =
      .ok (.key "身份" ((exactScope s g d).current p a (slot g d a))) := by
  let k := (exactScope s g d).dealt p a (slot g d a)
  let env1 := ("当前对象",V.key "卡" a)::env
  let env2 := ("未修正",V.key "身份" k)::env1
  have key : eval lib snap env1 (v "当前对象") = .ok (.key "卡" a) := by rw [v,eval.eq_2]; rfl
  have given : eval lib snap env1 (dealRole (v "当前对象")) = .ok (.key "身份" k) :=
    b.toTable.dealt mem valid (by decide) (by decide) (by decide) key
  have name : env2.lookup "当前对象" = some (.key "卡" a) := rfl
  have now : eval lib snap env2 originalRole = .ok (.key "身份" k) := by rw [originalRole,v,eval.eq_2];rfl
  have number : eval lib snap env2 (.bin .add (rawCount subject (token "不安"))
      (rawCount subject (token "绝"))) = .ok (.n (p.uneasy a)) :=
    eval_at_bin .add (b.raw valid name) (b.raw valid name)
  have hsa : eval lib snap env2 ((f "y").eq (rule "HSA.R1")) = .ok (.b (g.p.y == "HSA.R1")) := by
    simp [E.eq,rule,E.key,eval,f,readAt,b.main,need,Bind.bind,Except.bind,Binary.apply,Pure.pure,Except.pure]
    apply Bool.eq_iff_iff.mpr
    simp
  have virus := and_eval (same_role now "平民") (and_eval
    (or_eval (b.owns "BTX.R8") (b.owns "BTX+.R8")) (and_eval (enough number 3) true_eval))
  have other := and_eval (b.owns "AHR.R10") (and_eval (gauge_read b.full b.meter b.sync)
    (and_eval (among now ["平民","因果残片"]) (and_eval (enough (b.varieties valid name) 2) true_eval)))
  have corpse := and_eval hsa (and_eval (b.gone name)
    (and_eval (among now ["平民","胆小鬼","纸老虎"]) true_eval))
  have live := and_eval (b.living name) (or_eval virus other)
  rw [Deal.current,eval_at_bind arg,eval_at_bind given]
  simp only [every,List.foldr,subject,originalRole] at live corpse ⊢
  rw [eval_cond live,eval_cond corpse,Scope.current]
  simp only [show (exactScope s g d).plan = g.p from rfl,Bool.and_true,Bool.and_assoc,k]
  split <;> first | rw [role,E.key,eval.eq_1]; rfl | skip
  split
  · rw [role,E.key,eval.eq_1];rfl
  · exact now

end Joint.ModuleSupport.Real
