import Protagonist.ModuleEndJudged

/-! 原式按“判定项”字面值选择分支。标签及顺序直接取 G9 语法，
    重组成原式的定义等式避免另抄一份规则目录。 -/
namespace Joint.ModuleSupport.Delta
open Rule Rule.Machine Rule.Space.Cost Rule.Space.Safety Rule.Progress Rule.Deal.Evidence
  Rule.Deal Rule.Casting SlotRelation CastStage Real Origin Origins
set_option maxRecDepth 26000
set_option maxHeartbeats 2400000

abbrev Clauses := List (List V × E)

def gates : E → Clauses
  | .cond (.cond (.bin .member (.lit (.many .seq _ ks)) _) x _) _ more => (ks,x)::gates more
  | _ => []

def clause (xs : List V) (x : E) :=
  both ((E.lit (.many .seq ruleT xs)).has (v "判定项")) x

def rebuild : Clauses → E
  | [] => E.b false
  | (ks,x)::more => either (clause ks x) (rebuild more)

def parts (k : String) : Clauses → List E
  | [] => []
  | (ks,x)::more =>
    if ks.contains (.key "规则" k) then x :: parts k more else parts k more

def keyed (k : String) : Row := ("判定项",.key "规则" k)::unitEnv

theorem rebuild_exact : rebuild (gates judged) = judged := rfl

theorem clause_eval (lib : Library) (snap : Snapshot) (k : String) (vs : List V) (x : E) :
    eval lib snap (keyed k) (clause vs x) =
      if vs.contains (.key "规则" k) then eval lib snap (keyed k) x else .ok (.b false) := by
  have read : eval lib snap (keyed k) ((E.lit (.many .seq ruleT vs)).has (v "判定项")) =
      .ok (.b (vs.contains (.key "规则" k))) := by
    rw [E.has,eval.eq_5,eval.eq_1,v,eval.eq_2];rfl
  rw [clause,both,Death.eval_cond read]
  split <;> first | rfl | rw [E.b,eval.eq_1];rfl

theorem selected_eval (lib : Library) (snap : Snapshot) (k : String) (xs : Clauses) :
    eval lib snap (keyed k) (rebuild xs) =
      eval lib snap (keyed k) (someOf (parts k xs)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨ks,x⟩ := x
    rw [rebuild,either,eval.eq_6,clause_eval,ih,parts]
    split
    · rw [show someOf (x :: parts k xs) = either x (someOf (parts k xs)) from rfl, either,eval.eq_6]
    · rfl

def testsFor (k : String) := parts k (gates judged)

theorem hit_test (u : State) (k : String) :
    RuleHit u k ↔ eval judgements (view 80 u) (keyed k)
        (someOf (testsFor k)) = .ok (.b true) := by
  rw [testsFor,← selected_eval,rebuild_exact];rfl

theorem hit_one {k : String} {e : E} (test : testsFor k = [e]) (u : State) :
    RuleHit u k ↔ eval judgements (view 80 u) (keyed k) e = .ok (.b true) := by
  rw [hit_test,test,someOf,List.foldr_cons,List.foldr_nil]
  constructor
  · intro yes
    rcases or_cond yes with yes|no
    · exact yes.1
    · have impossible := no.2
      rw [E.b,eval.eq_1] at impossible;cases impossible
  · intro yes
    rw [either,Death.eval_cond yes,if_pos rfl,E.b,eval.eq_1];rfl

theorem hit_none {k : String} (none : testsFor k = []) (u : State) : ¬RuleHit u k := by
  rw [hit_test,none,someOf,List.foldr_nil,E.b,eval.eq_1]
  intro eq;cases eq

end Joint.ModuleSupport.Delta
