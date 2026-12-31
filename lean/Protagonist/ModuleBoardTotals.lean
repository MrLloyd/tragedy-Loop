import Protagonist.ModuleBoardStock

/-! 角色序列证明。区域和角色实物总数只依赖其多重集。
    遍历死亡栏时删去“移除”，保留其余尸体，不额外施加生者条件。 -/
namespace Joint.ModuleSupport.Real
open Rule Rule.Machine Rule.Deal Rule.Deal.Evidence Rule.Space Rule.Space.Cost
  Rule.Space.Safety Rule.Progress Rule.Death SlotRelation CastStage Delta Origin
open Rule.Casting hiding card
set_option maxRecDepth 21000
set_option maxHeartbeats 1600000

variable {s : Seed} {g : Input} {d : Digits} {a : String} {snap : Snapshot}
  {p : Panel} {r : Row} {lib : Library} {env : Row} {x : E}
  {q : Query} {root t : State}

theorem Board.bodies (b : Board s g d r p snap) (pos : Invariant.Position r) (lib : Library) (env : Row) :
    ∃ ys : List String, eval lib snap env Round.bodies = .ok (.many .seq cardT (ys.map (V.key "卡"))) ∧
      ys.Perm (p.dead.filter (p.zone · != "移除")) := by
  obtain ⟨_,read,typed⟩ := b.full "dead" _ rfl
  obtain ⟨xs,rfl,all⟩ := typed_many typed
  obtain ⟨ys,rfl⟩ := key_rows all
  have same (a : String) : a ∈ ys ↔ a ∈ p.dead := by
    rw [b.sites.dead,Invariant.items,read];simp
  have nodup : ys.Nodup := by
    have unique := pos.noCopy
    rw [Invariant.items,read] at unique
    exact no_dupes (V.key "卡") unique
  refine ⟨ys.filter (p.zone · != "移除"),?_,(permuted nodup b.sites.dead_unique same).filter _⟩
  unfold Round.bodies
  refine Origin.keep_eval (by decide) (field_now (b.dead.trans read)) ?_ (by intros;rfl)
  intro a _ vs
  let ctx := ("尸",V.key "卡" a)::("累计." ++ "尸",V.many .seq cardT vs)::env
  have arg : eval lib snap ctx (v "尸") = .ok (.key "卡" a) := by rw [v,eval.eq_2];rfl
  have away : eval lib snap ctx (area "移除") = .ok (.key "区域" "移除") := by rw [area,E.key,eval.eq_1];rfl
  have here := b.region (k:="实区") (by decide) (by decide) arg
  change eval lib snap ctx _ = _
  rw [neg,no,E.eq,atArea,eval_at_un _ (eval_at_bin _ here away)]
  simp only [Binary.apply,Unary.apply,Except.ok.injEq,V.b.injEq]
  apply Bool.eq_iff_iff.mpr
  simp

theorem sum_perm {xs ys : List Nat} (perm : xs.Perm ys) : xs.sum = ys.sum := by
  induction perm with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap x y xs => simp [Nat.add_left_comm]
  | trans _ _ ih jh => exact ih.trans jh

theorem iter_sum {name : String} {e : E} {xs : List String} (ne : "累计." ++ name ≠ name)
    (value : String → Nat) (test : ∀ a ∈ xs, ∀ n,
      iter lib snap env name e (.n n) (.key "卡" a) = .ok (.n (value a))) (n : Nat) :
    (xs.map (V.key "卡")).foldlM (iter lib snap env name (.bin .add (acc name) e)) (.n n) =
      .ok (.n (n + (xs.map value).sum)) := by
  induction xs generalizing n with
  | nil => rfl
  | cons x xs ih =>
    have add : iter lib snap env name (.bin .add (acc name) e) (.n n) (.key "卡" x) =
        .ok (.n (n + value x)) := by
      have arg := test x List.mem_cons_self n
      unfold iter at arg ⊢
      refine eval_at_bin .add (a:=.n n) ?_ arg
      simp only [acc,v,eval.eq_2,List.lookup_cons,show ("累计." ++ name == name) = false by simp [ne],beq_self_eq_true,need]
    rw [List.map_cons,List.foldlM_cons,add,List.map_cons,List.sum_cons,← Nat.add_assoc]
    exact ih (fun y mem => test _ (List.mem_cons_of_mem _ mem)) _

theorem summed {name : String} {e : E} {xs ys : List String} (ne : "累计." ++ name ≠ name)
    (read : eval lib snap env x = .ok (.many .seq cardT (xs.map (V.key "卡"))))
    (perm : xs.Perm ys) (value : String → Nat)
    (test : ∀ a ∈ ys, ∀ n, iter lib snap env name e (.n n) (.key "卡" a) = .ok (.n (value a))) :
    eval lib snap env (Round.sumOf name x e) = .ok (.n (ys.map value).sum) := by
  rw [Round.sumOf,eval.eq_8,read,E.n,eval.eq_1,← sum_perm (perm.map value)]
  simpa only [Nat.zero_add] using iter_sum (lib:=lib) (snap:=snap) (env:=env) (e:=e)
    (xs:=xs) ne value (fun a m => test _ (perm.subset m)) 0

end Joint.ModuleSupport.Real
