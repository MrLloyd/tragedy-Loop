import Rules.ProgressStamp
namespace Rule.Progress
open Casting Deal Deal.Evidence Rule.Space Rule.Space.Cost Rule.Space.Safety Machine

def plainPermit (owner : E) (k : String) (g : E) :=
  sameE g (Round.fresh owner k "阶段") || sameE g (Round.fresh owner k "日") ||
  sameE g (Round.fresh owner k "轮")

def allows (owner : E) (k : String) : E → Bool
  | .cond a b (.lit (.b false)) => allows owner k a || allows owner k b
  | g => plainPermit owner k g

def supports (owner : E) (k : String) : E → Bool
  | .lit (.many .seq _ []) => true
  | .cond g a b => (allows owner k g || supports owner k a) && supports owner k b
  | _ => false

def CleanScope (owner : E) := Away owner "完成行" && Away owner ("累计." ++ "完成行")

theorem allowed_free {owner k g lib s env} (clean : CleanScope owner = true)
    (checked : allows owner k g = true)
    (run : eval lib s env g = .ok (.b true)) : FreeAt lib s env owner k := by
  induction g using allows.induct with
  | case1 a b ia ib =>
    obtain ⟨hit,other⟩ := checked_both (a := a) (b := b) run
    rw [allows,Bool.or_eq_true] at checked
    exact checked.elim (fun h => ia h hit) (fun h => ib h other)
  | case2 g ne =>
    rw [allows,plainPermit] at checked
    · simp only [Bool.or_eq_true] at checked
      obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp clean
      rcases checked with (e|e)|e <;> rw [sameE_eq e] at run <;> exact fresh_stamp x y run
    · exact ne

theorem supported_free {owner k input lib s env out x} (clean : CleanScope owner = true)
    (checked : supports owner k input = true)
    (run : eval lib s env input = .ok out) (seen : Has x out) : FreeAt lib s env owner k := by
  induction input using supports.induct with
  | case1 t =>
    rw [eval.eq_1] at run
    cases run
    obtain ⟨_,_,_,e,m⟩ := seen
    cases e
    contradiction
  | case2 g a b ia ib =>
    rw [supports,Bool.and_eq_true,Bool.or_eq_true] at checked
    rcases or_cond run with ⟨guard,value⟩|⟨_,value⟩
    · exact checked.1.elim (fun h => allowed_free clean h guard) (fun h => ia h value)
    · exact ib checked.2 value
  | case3 _ _ _ => rw [supports] at checked <;> first | assumption | contradiction

abbrev Signs := List (Bool × E)
def confirms (owner : E) (key : String) (fact : Bool × E) :=
  if fact.1 then allows owner key fact.2 else supports owner key fact.2

def Justified (lib : Library) (s : Snapshot) (env : Row) (owner : E) (facts : Signs) :=
  ∀ k, facts.any (confirms owner k) = true → FreeAt lib s env owner k

theorem add_choice {s lib env owner g facts} (clean : CleanScope owner = true)
    (prior : Justified lib s env owner facts)
    (run : eval lib s env g = .ok (.b true)) :
    Justified lib s env owner ((true,g)::facts) := by
  intro k checks
  rw [List.any_cons,Bool.or_eq_true] at checks
  exact checks.elim (fun h => allowed_free clean h run) (prior k)

theorem add_source {s lib env owner input facts u x prev i a}
    (clean : CleanScope owner = true) (prior : Justified lib s env owner facts)
    (one : Away owner i = true) (two : Away owner a = true)
    (run : eval lib s env input = .ok u) (seen : Has x u) :
    Justified lib s ((i,x)::(a,prev)::env) owner ((false,input)::facts) := by
  intro k checks
  rw [List.any_cons,Bool.or_eq_true] at checks
  have ok : FreeAt lib s env owner k :=
    checks.elim (fun h => supported_free clean h run seen) (prior k)
  intro d p w day phase active
  rw [away_eval one,away_eval two] at active
  exact ok d p w day phase active

end Rule.Progress
