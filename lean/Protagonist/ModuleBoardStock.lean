import Protagonist.ModuleBoardLive

/-! G8 与 G9 对实物数的通用读取。扣加项和数覆盖原环境的两个变量，
    通过静态无涉性检查排除捕获。绝望、希望修正按每个角色独立截零。 -/
namespace Joint.ModuleSupport.Real
open Rule Rule.Machine Rule.Deal Rule.Deal.Evidence Rule.Space Rule.Space.Cost
  Rule.Space.Safety Rule.Progress Rule.Death SlotRelation CastStage Delta Origin
open Rule.Casting hiding card
set_option maxRecDepth 21000
set_option maxHeartbeats 1600000

variable {s : Seed} {g : Input} {d : Digits} {a : String} {snap : Snapshot}
  {p : Panel} {r : Row} {lib : Library} {env : Row} {x : E}

def unrestricted (x : E) : Bool :=
  Ledger.independent "卡注入" x && SameBatch.avoids "扣加项" x && SameBatch.avoids "数" x

theorem Board.counter (b : Board s g d r p snap)
    (valid : a ∈ characterNames) (free : unrestricted x)
    (arg : eval lib snap env x = .ok (.key "卡" a)) (k : String) :
    eval lib snap env (Stock.count x k) = .ok (.n (p.count a k)) := by
  obtain ⟨xs,lk,_⟩ := b.stock
  rw [b.sync.count a k _ lk]
  refine Ledger.total_exact (field_now (b.funds.trans lk)) ?_
  obtain ⟨both,n⟩ := Bool.and_eq_true_iff.mp free
  obtain ⟨card,item⟩ := Bool.and_eq_true_iff.mp both
  intro z m
  let ctx := ("扣加项",Ledger.row z)::("数",V.n m)::env
  have read : eval lib snap ctx x = .ok (.key "卡" a) :=
    (SameBatch.omission lib snap _ _ _ x item []).trans
      ((SameBatch.omission lib snap _ _ _ x n []).trans arg)
  have key : eval lib snap ctx (token k) = .ok (.key "种类" k) := by rw [token,E.key,eval.eq_1]; rfl
  exact eval_at_bin .pair (Ledger.card_value card read valid) key

theorem Board.uneasy (b : Board s g d r p snap)
    (valid : a ∈ characterNames) (free : unrestricted x)
    (arg : eval lib snap env x = .ok (.key "卡" a)) :
    eval lib snap env (Stock.uneasy x) = .ok (.n (p.uneasy a)) :=
  eval_at_bin .add (b.counter valid free arg "不安") (b.counter valid free arg "绝")

theorem Board.friendly (b : Board s g d r p snap)
    (valid : a ∈ characterNames) (free : unrestricted x)
    (arg : eval lib snap env x = .ok (.key "卡" a)) :
    eval lib snap env (Stock.friendly x) = .ok (.n (p.friendly a)) :=
  eval_at_bin .add (b.counter valid free arg "友") (b.counter valid free arg "希")

theorem Board.local_plot (b : Board s g d r p snap)
    (valid : a ∈ characterNames) (free : unrestricted x)
    (arg : eval lib snap env x = .ok (.key "卡" a)) :
    eval lib snap env (Stock.localPlot x) = .ok (.n (p.localPlot a)) :=
  eval_at_bin .sub (eval_at_bin .add (b.counter valid free arg "密") (b.counter valid free arg "绝"))
    (b.counter valid free arg "希")

theorem Board.gauge_value (b : Board s g d r p snap) (lib : Library) (env : Row) :
    eval lib snap env Stock.meter = .ok (.n p.meter) := by
  obtain ⟨_,read,typed⟩ := b.full "meter" _ rfl
  rw [b.sync.meter,gauge,read]
  rcases typed_opt typed with rfl|⟨_,rfl,t⟩
  · rw [Stock.meter,Casting.get,eval.eq_5,field_now (b.meter.trans read),E.n,eval.eq_1];rfl
  · obtain ⟨n,rfl⟩ := typed_nat t
    rw [Stock.meter,Casting.get,eval.eq_5,field_now (b.meter.trans read),E.n,eval.eq_1];rfl

end Joint.ModuleSupport.Real
