import Rules.Round
import Space.CostTrace

namespace Rule.Progress
open Rule.Space.Cost Machine

/-- 两次界点之间的路径。每个内部来源都避开界点，只约束来源，不约束末态。 -/
def stops := ["轮初任意","五任意","六友好","九任意","换日","分流","答题"]
def Off (s : State) := ∀ k ∈ stops, s.pc ≠ pcAt k

inductive Leg : State → State → Prop where
  | halt (s : State) : Leg s s
  | step {s m t l}
      (skip : Off s)
      (edge : reviewStep Round.program s Round.policy l = .ok m)
      (next : Leg m t) : Leg s t

theorem Leg.reachable {s t first} (path : Leg s t) (reach : Reach Round.program first s) :
    Reach Round.program first t := by
  induction path with
  | halt => exact reach
  | step _ edge _ ih => exact ih (.extend reach (reviewStep_iff.mp edge).1)

theorem Leg.last {s t} (path : Leg s t) :
    s = t ∨ ∃ u l, Leg s u ∧ Off u ∧ reviewStep Round.program u Round.policy l = .ok t := by
  induction path with
  | halt => exact .inl rfl
  | step skip edge next ih =>
    rcases ih with rfl|⟨u,l,prior,off,one⟩
    · exact .inr ⟨_,_,.halt _,skip,edge⟩
    · exact .inr ⟨u,l,.step skip edge prior,off,one⟩

end Rule.Progress
