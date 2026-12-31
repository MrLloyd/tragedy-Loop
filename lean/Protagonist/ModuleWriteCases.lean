import Protagonist.PlotSupport
import Protagonist.ModuleDeltaSingle
namespace Joint.ModuleSupport.Delta
set_option maxHeartbeats 1300000
set_option maxRecDepth 16000
theorem public_branches {α : Type} (r : List String)
    (h₁ h₂ h₃ h₄ : String → α) (h₅ : String → List String → α) (h₆ h₇ : String → String → α)
    (s : α) (P : List String → α → Prop)
    (phase : ∀ x, P ["阶段","=",x] (h₁ x))
    (cycle : ∀ x, P ["轮","=",x] (h₂ x))
    (day : ∀ x, P ["日","=",x] (h₃ x))
    (territory : ∀ x, P ["领地","=",x] (h₄ x))
    (card : ∀ x ts, P ("角色"::x::"="::ts) (h₅ x ts))
    (attach : ∀ x y, P ["附着",x,"=",y] (h₆ x y))
    (counter : ∀ x y, P ["实物",x,"密","=",y] (h₇ x y))
    (skip : ∀ x, P x s) :
    P r (Plot.Public.write.match_2 (fun _ => α) r h₁ h₂ h₃ h₄ h₅ h₆ h₇ (fun _ => s)) := by
  cases r with
  | nil => exact skip _
  | cons first tail =>
    delta Plot.Public.write.match_2
    dsimp only
    repeat' first
    | exact skip _
    | apply phase | apply cycle | apply day | apply territory | apply card | apply attach | apply counter
    | (split <;> subst_vars <;> try dsimp only)
    | (cases tail <;> first | exact skip _ | apply phase | apply cycle | apply day | apply territory | apply attach | apply counter | rename_i next tail) <;> try dsimp only

theorem cases_public (s : Plot.Public) (r : Coord) (P : Coord → Plot.Public → Prop)
    (phase : ∀ x, P ["阶段","=",x] (s.write ["阶段","=",x]))
    (cycle : ∀ x, P ["轮","=",x] (s.write ["轮","=",x]))
    (day : ∀ x, P ["日","=",x] (s.write ["日","=",x]))
    (territory : ∀ x, P ["领地","=",x] (s.write ["领地","=",x]))
    (card : ∀ x ts, P ("角色"::x::"="::ts) (s.write ("角色"::x::"="::ts)))
    (attach : ∀ x y, P ["附着",x,"=",y] (s.write ["附着",x,"=",y]))
    (counter : ∀ x y, P ["实物",x,"密","=",y] (s.write ["实物",x,"密","=",y]))
    (skip : ∀ x, P x s) : P r (s.write r) := by
  delta Plot.Public.write
  apply public_branches
  · exact phase
  · exact cycle
  · exact day
  · exact territory
  · exact card
  · exact attach
  · exact counter
  · exact skip

end Joint.ModuleSupport.Delta
