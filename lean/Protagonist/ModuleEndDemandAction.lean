import Protagonist.ModuleEndPrefix

/-! 失败请求和死亡袋取自同一次声明。所有可能使 askFailure 成立的
    项均给出空死亡袋，未命中的缺省项也通过同一检查。 -/
namespace Joint.ModuleSupport.Delta
open Rule Rule.Machine Rule.Space.Cost Rule.Space.Safety Rule.Progress Rule.Deal.Evidence
  Rule.Deal Rule.Casting SlotRelation CastStage Real Origin Origins
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

variable {a : String} {root u : State} {e : Section}
  {q : Query} {r : Seed} {g : Input} {d : Digits} {cap i : Nat}
  {env : Row} {raw : V} {old : List Message}


open StartRound
variable {s t x y : State} {k : String} {vis : Joint.View} {b : Read}
    {pre tail xs : List Read} {n : Normal} {l : Label} {ms : List Message}


namespace Prior
open Rule.Agree Rule.Source Rule.Event.Evidence
open Rule.Space
variable {mid post : Snapshot} {wire : V} {j : Lean.Json}
  {num cycle : Nat} {title : String} {rs : List Read}
  {lib : Library} {snap : Snapshot} {v1 v2 : V} {expr : E} {val : V}


def Compatible (p : V) := ∀ x, p = .pair x (.b true) → x = release
def path : List Way := [.right,.right,.right,.right,.right]

def paired : E → List Way → Bool
  | .bin .pair x f, [] => sameE f (.b false) || sameE x Death.empty
  | _,_ => false

theorem consistent {ds : List Way}
    (shape : inspect paired expr ds = true) (run : eval lib snap env expr = .ok val) :
    InPath Compatible ds val := by
  apply inspect_ok (valid := fun _ => True) _ _ shape trivial run
  · intros; trivial
  intro env _ e js leaf y ran
  unfold paired at leaf
  split at leaf <;> try contradiction
  obtain ⟨a,b,left,right,rfl⟩ := Rule.Event.Routes.pair_run ran
  intro x eq
  cases eq
  rcases Bool.or_eq_true_iff.mp leaf with no|empty
  · rw [sameE_eq no,E.b,eval.eq_1] at right
    cases right
  · rw [sameE_eq empty,Death.empty,E.empty,eval.eq_1] at left
    cases left;rfl

theorem statement (run : eval Round.program.library snap env
    (.call "G12.声明" Flow.x) = .ok val) : InPath Compatible path val := by
  have link : locate actionFormula.key Round.program.library =
      some (actionFormula,Round.program.library.drop 2) := rfl
  obtain ⟨input,_,decl⟩ := Rule.Event.Bound.call_result link run
  change eval (Round.program.library.drop 2) snap [("输入",input)] Round.actTaken = .ok val at decl
  unfold Round.actTaken at decl
  refine lookup_tagged ?_ ?_ (by decide) decl
  · intro rows table
    have second : locate actionTable.key (Round.program.library.drop 2) =
        some (actionTable,Round.program.library.drop 3) := rfl
    obtain ⟨_,_,body⟩ := Rule.Event.Bound.call_result second table
    exact consistent (by decide +kernel) body
  · intro v fallback
    exact consistent (by decide +kernel) fallback

def sourcePair := (E.call "G12.声明" Flow.x).second.second.second.second.second

theorem force_empty (yes : eval Round.program.library snap env sourcePair.second = .ok (.b true))
    (read : eval Round.program.library snap env actionRequests = .ok val) : val = release := by
  change eval _ _ _ sourcePair.first = _ at read
  rw [E.first,eval.eq_4] at read
  obtain ⟨pair,e,tail⟩ := ok_bind read
  rw [E.second,eval.eq_4,e] at yes
  have same : Compatible pair := by
    change InPath Compatible [] pair
    refine unright ?_ e
    intro _ a; refine unright ?_ a
    intro _ b; refine unright ?_ b
    intro _ c; refine unright ?_ c
    intro _ d; refine unright ?_ d
    exact fun _ => statement
  cases pair <;> try contradiction
  cases yes;cases tail
  exact same _ rfl

end Prior

end Joint.ModuleSupport.Delta
