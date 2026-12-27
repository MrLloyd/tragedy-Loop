import Rules.EventKeyPath
import Finite.EventFresh

namespace Rule.Source
open Casting Space.Cost Space.Safety Deal.Evidence Agree
set_option maxRecDepth 8000
set_option maxHeartbeats 1700000

def Tagged (id : V) := InPath (· = id)
def stampPath : List Way := [.each,.left]
def actionPath : List Way := [.right,.right,.right,.right,.right,.left,.each,.left]
def currentLeaf (e : E) (path : List Way) := path.isEmpty && sameE e Stock.nowId

theorem current_tagged {lib s env ids n x path result} (data : Frozen s ids n)
    (shape : inspect currentLeaf x path = true)
    (run : eval lib s env x = .ok result) :
    Tagged (.n (fresh ids n)) path result := by
  refine inspect_ok (valid := fun _ => True) ?_ ?_ shape trivial run
  · intros; trivial
  · intro env _ arg ds h out e
    simp only [currentLeaf,Bool.and_eq_true,List.isEmpty_iff] at h
    rw [h.1]
    rw [sameE_eq h.2,fresh_exact data] at e
    cases e
    rfl

theorem lookup_tagged {lib s env src k needle fallback out path}
    {P : V → Prop}
    (source : ∀ rows, eval lib s env src = .ok rows → InPath P (.each::.right::path) rows)
    (otherwise : ∀ r, eval lib s env fallback = .ok r → InPath P path r)
    (different : ("命中." ++ k == k) = false)
    (run : eval lib s env (Deal.lookup k src needle fallback) = .ok out) :
    InPath P path out := by
  rw [Deal.lookup,eval.eq_8] at run
  obtain ⟨_,rows,rest⟩ := ok_bind run
  split at rest <;> try contradiction
  obtain ⟨_,ini,rest⟩ := ok_bind rest
  refine accumulates (InPath P path) (otherwise _ ini) rest ?_
  intro a x b hx ha e
  rcases Event.Bound.cond_result e with hit | miss
  · rw [E.second,eval.eq_4] at hit
    obtain ⟨_,get,snd⟩ := ok_bind hit
    simp only [v,eval.eq_2,List.lookup_cons,beq_self_eq_true,need,Except.ok.injEq] at get
    cases get
    cases x <;> try contradiction
    cases snd
    exact source _ rows _ ⟨_,_,_,rfl,hx⟩ _ _ rfl
  · simp only [v,eval.eq_2,List.lookup_cons,different,beq_self_eq_true,need,Except.ok.injEq] at miss
    cases miss
    exact ha

theorem unleft {ds lib s env src out} {P : V → Prop}
    (before : ∀ x, eval lib s env src = .ok x → InPath P (.left::ds) x)
    (run : eval lib s env (E.first src) = .ok out) : InPath P ds out := by
  rw [E.first,eval.eq_4] at run
  obtain ⟨a,e,x⟩ := ok_bind run
  cases a <;> try contradiction
  cases x
  exact before _ e _ _ rfl

theorem unright {ds lib s env src out} {P : V → Prop}
    (before : ∀ x, eval lib s env src = .ok x → InPath P (.right::ds) x)
    (run : eval lib s env (E.second src) = .ok out) : InPath P ds out := by
  rw [E.second,eval.eq_4] at run
  obtain ⟨a,e,x⟩ := ok_bind run
  cases a <;> try contradiction
  cases x
  exact before _ e _ _ rfl

def actionFormula : Formula :=
  ⟨"G12.声明","输入",Round.optionT,.pair Round.stampT Round.payloadT,Round.actTaken⟩
def actionTable := pureDef "G12.J任意" (seqT Round.powerT) Round.powersTable
def actionRequests := (E.call "G12.声明" Flow.x).second.second.second.second.second.first
theorem powers_checked : inspect currentLeaf Round.powersTable (.each::.right::actionPath) = true :=
  by decide +kernel

theorem action_tagged {s env ids n out}
    (data : Frozen s ids n)
    (run : eval Round.program.library s env actionRequests = .ok out) :
    Tagged (.n (fresh ids n)) stampPath out := by
  unfold actionRequests at run
  unfold Tagged
  refine unleft ?_ run
  intro _ a; refine unright ?_ a
  intro _ b; refine unright ?_ b
  intro _ c; refine unright ?_ c
  intro _ d; refine unright ?_ d
  intro _ e; refine unright ?_ e
  intro result call
  have link : locate actionFormula.key Round.program.library =
      some (actionFormula,Round.program.library.drop 2) := rfl
  obtain ⟨input,_,decl⟩ := Event.Bound.call_result link call
  change eval (Round.program.library.drop 2) s [("输入",input)] Round.actTaken = .ok result at decl
  unfold Round.actTaken at decl
  refine lookup_tagged ?_ ?_ (by decide) decl
  · intro rows table
    have second : locate actionTable.key (Round.program.library.drop 2) =
        some (actionTable,Round.program.library.drop 3) := rfl
    obtain ⟨_,_,body⟩ := Event.Bound.call_result second table
    exact current_tagged data powers_checked body
  · intro v fallback
    exact current_tagged data (path := actionPath) (by decide +kernel) fallback

end Rule.Source
