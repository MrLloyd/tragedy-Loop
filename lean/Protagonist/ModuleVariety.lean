import Protagonist.ModuleRealCount
import Protagonist.ModuleSites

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

structure Board (s : Seed) (g : Input) (d : Digits) (r : Row) (p : Panel) (snap : Snapshot)
    : Prop extends Table s g d r p snap where
  extra : snap.now.lookup "x" = some (.many .seq ruleT (g.p.x.map (V.key "规则")))
  stock : Ledger.Ready r
  funds : snap.now.lookup "tokens" = r.lookup "tokens"
  sites : Sites r p
  dead : snap.now.lookup "dead" = r.lookup "dead"
  loc : snap.now.lookup "loc" = r.lookup "loc"
  shown : Plot.shown r = Invariant.items r "loc"

variable {k : String}
theorem Board.raw (b : Board s g d r p snap)
    (valid : a ∈ characterNames) (name : env.lookup "当前对象" = some (.key "卡" a)) :
    eval lib snap env (rawCount (v "当前对象") (token k)) = .ok (.n (p.count a k)) := by
  have key : eval lib snap env (token k) = .ok (.key "种类" k) := by rw [token,E.key,eval.eq_1];rfl
  have arg : eval lib snap env (v "当前对象") = .ok (.key "卡" a) := by rw [v,eval.eq_2,name];rfl
  exact Real.funds b.stock b.funds b.sync valid (by rfl) (by decide +kernel) arg key

theorem Board.varieties (b : Board s g d r p snap)
    (valid : a ∈ characterNames) (name : env.lookup "当前对象" = some (.key "卡" a)) :
    eval lib snap env (variety (v "当前对象")) = .ok (.n (p.variety a)) := by
  let f := fun k => if 0 < p.count a k then [V.key "种类" k] else []
  let ks := klist "种类" Ledger.kinds
  have input : eval lib snap env ks = .ok (.many .seq tokenT (Ledger.kinds.map (V.key "种类"))) := by
    rw [show ks = klist "种类" Ledger.kinds from rfl,klist,eval.eq_1];rfl
  have hit : eval lib snap env (Casting.keep "筹种" ks tokenT
      (lt (.n 0) (rawCount (v "当前对象") (v "筹种")))) =
      .ok (.many .seq tokenT (Ledger.kinds.flatMap f)) := by
    apply flat_rows input
    intro k _ prev
    let e := ("筹种",V.key "种类" k)::("累计." ++ "筹种",V.many .seq tokenT prev)::env
    have key : eval lib snap e (v "筹种") = .ok (.key "种类" k) := by rw [v,eval.eq_2];rfl
    have arg : eval lib snap e (v "当前对象") = .ok (.key "卡" a) := by
      simp [v,eval,e,List.lookup_cons,name,need]
    have cnt := Real.funds b.stock b.funds b.sync valid (by decide +kernel) (by decide +kernel) arg key
    have yes : eval lib snap e (lt (.n 0) (rawCount (v "当前对象") (v "筹种"))) =
        .ok (.b (0 < p.count a k)) := by
      rw [lt,eval.eq_5,cnt,E.n,eval.eq_1];rfl
    refine ⟨tokenT,?_⟩
    rw [eval_cond yes]
    by_cases pos : 0 < p.count a k
    · simp [pos,E.one,eval.eq_4,key,f];rfl
    · simp [pos,E.empty,eval.eq_1,f];rfl
  have eq (ls : List String) : ls.flatMap f =
      (ls.filter (fun k => decide (0 < p.count a k))).map (V.key "种类") := by
    induction ls with
    | nil => rfl
    | cons k ks ih => by_cases pos : 0 < p.count a k <;> simp [List.filter_cons,pos,ih,f]
  change eval lib snap env (Casting.keep "筹种" ks tokenT
      (lt (.n 0) (rawCount (v "当前对象") (v "筹种")))).size = _
  rw [E.size,eval.eq_4,hit,eq,number_varieties b.stock b.sync a]
  simp [Bind.bind,Except.bind,Unary.apply]

end Joint.ModuleSupport.Real
