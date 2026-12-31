import Protagonist.ModuleWriteCases

/-! 模块盘差对每类规范键的实际写入分支，以及剩余行的恒等写入。 -/
namespace Joint.ModuleSupport.Delta
set_option maxHeartbeats 2700000
set_option maxRecDepth 16000
theorem branch {α : Type} {Q : α → Prop} {c : Prop} [Decidable c]
    {f : c → α} {g : ¬ c → α} (l : ∀ h, Q (f h)) (r : ∀ h, Q (g h)) :
    Q (@Decidable.rec c (fun _ => α) g f ‹Decidable c›) := by
  cases ‹Decidable c›
  · apply r
  · apply l

theorem panel_branches {α : Type} (r : List String)
    (h₁ h₂ h₃ h₄ h₅ : String → α) (h₆ : String → List String → α)
    (h₇ : String → String → String → α) (h₈ : String → String → α) (h₉ h₁₀ : List String → α)
    (s : α) (P : List String → α → Prop)
    (phase : ∀ x, P ["阶段","=",x] (h₁ x))
    (day : ∀ x, P ["日","=",x] (h₂ x))
    (cycle : ∀ x, P ["轮","=",x] (h₃ x))
    (meter : ∀ x, P ["槽","=",x] (h₄ x))
    (territory : ∀ x, P ["领地","=",x] (h₅ x))
    (card : ∀ x ts, P ("角色"::x::"="::ts) (h₆ x ts))
    (counter : ∀ x k y, P ["实物",x,k,"=",y] (h₇ x k y))
    (attach : ∀ x y, P ["附着",x,"=",y] (h₈ x y))
    (death : ∀ ts, P ("标志"::"死亡"::"="::ts) (h₉ ts))
    (contact : ∀ ts, P ("标志"::"沟通"::"="::ts) (h₁₀ ts))
    (skip : ∀ x, P x s) :
    P r (Panel.write.match_2 (fun _ => α) r h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ (fun _ => s)) := by
  cases r with
  | nil => exact skip _
  | cons first tail =>
    delta Panel.write.match_2
    conv => arg 2; whnf
    refine branch (c := first = "阶段") (Q := P (first::tail)) ?_ ?_ <;> intro h
    · subst first
      cases tail with
      | nil => exact skip _
      | cons x ys =>
        conv => arg 2; whnf
        refine branch (c := x = "=") (Q := P _) ?_ ?_ <;> intro h
        · subst x
          cases ys with
          | nil => exact skip _
          | cons y t =>
            cases t with
            | nil => exact phase y
            | cons => exact skip _
        · exact skip _
    conv => arg 2; whnf
    refine branch (c := first = "日") (Q := P _) ?_ ?_ <;> intro h
    · subst first
      cases tail with
      | nil => exact skip _
      | cons x ys =>
        conv => arg 2; whnf
        refine branch (c := x = "=") (Q := P _) ?_ ?_ <;> intro h
        · subst x
          cases ys with
          | nil => exact skip _
          | cons y t =>
            cases t with
            | nil => exact day y
            | cons => exact skip _
        · exact skip _
    conv => arg 2; whnf
    refine branch (c := first = "轮") (Q := P _) ?_ ?_ <;> intro h
    · subst first
      cases tail with
      | nil => exact skip _
      | cons x ys =>
        conv => arg 2; whnf
        refine branch (c := x = "=") (Q := P _) ?_ ?_ <;> intro h
        · subst x
          cases ys with
          | nil => exact skip _
          | cons y t =>
            cases t with
            | nil => exact cycle y
            | cons => exact skip _
        · exact skip _
    conv => arg 2; whnf
    refine branch (c := first = "槽") (Q := P _) ?_ ?_ <;> intro h
    · subst first
      cases tail with
      | nil => exact skip _
      | cons x ys =>
        conv => arg 2; whnf
        refine branch (c := x = "=") (Q := P _) ?_ ?_ <;> intro h
        · subst x
          cases ys with
          | nil => exact skip _
          | cons y t =>
            cases t with
            | nil => exact meter y
            | cons => exact skip _
        · exact skip _
    conv => arg 2; whnf
    refine branch (c := first = "领地") (Q := P _) ?_ ?_ <;> intro h
    · subst first
      cases tail with
      | nil => exact skip _
      | cons x ys =>
        conv => arg 2; whnf
        refine branch (c := x = "=") (Q := P _) ?_ ?_ <;> intro h
        · subst x
          cases ys with
          | nil => exact skip _
          | cons y t =>
            cases t with
            | nil => exact territory y
            | cons => exact skip _
        · exact skip _
    conv => arg 2; whnf
    refine branch (c := first = "角色") (Q := P _) ?_ ?_ <;> intro h
    · subst first
      cases tail with
      | nil => exact skip _
      | cons a ys =>
        cases ys with
        | nil => exact skip _
        | cons x zs =>
          conv => arg 2; whnf
          refine branch (c := x = "=") (Q := P _) ?_ ?_ <;> intro h
          · subst x
            exact card a zs
          · exact skip _
    conv => arg 2; whnf
    refine branch (c := first = "实物") (Q := P _) ?_ ?_ <;> intro h
    · subst first
      cases tail with
      | nil => exact skip _
      | cons a ys =>
        cases ys with
        | nil => exact skip _
        | cons k zs =>
          cases zs with
          | nil => exact skip _
          | cons x rest =>
            conv => arg 2; whnf
            refine branch (c := x = "=") (Q := P _) ?_ ?_ <;> intro h
            · subst x
              cases rest with
              | nil => exact skip _
              | cons y last =>
                cases last with
                | nil => exact counter a k y
                | cons => exact skip _
            · exact skip _
    conv => arg 2; whnf
    refine branch (c := first = "附着") (Q := P _) ?_ ?_ <;> intro h
    · subst first
      cases tail with
      | nil => exact skip _
      | cons a ys =>
        cases ys with
        | nil => exact skip _
        | cons x zs =>
          conv => arg 2; whnf
          refine branch (c := x = "=") (Q := P _) ?_ ?_ <;> intro h
          · subst x
            cases zs with
            | nil => exact skip _
            | cons k rest =>
              cases rest with
              | nil => exact attach a k
              | cons => exact skip _
          · exact skip _
    conv => arg 2; whnf
    refine branch (c := first = "标志") (Q := P _) ?_ ?_ <;> intro h
    · subst first
      cases tail with
      | nil => exact skip _
      | cons a ys =>
        conv => arg 2; whnf
        refine branch (c := a = "死亡") (Q := P _) ?_ ?_ <;> intro h
        · subst a
          cases ys with
          | nil => exact skip _
          | cons x ts =>
            conv => arg 2; whnf
            refine branch (c := x = "=") (Q := P _) ?_ ?_ <;> intro h
            · subst x
              exact death ts
            · exact skip _
        · conv => arg 2; whnf
          refine branch (c := a = "沟通") (Q := P _) ?_ ?_ <;> intro h
          · subst a
            cases ys with
            | nil => exact skip _
            | cons x ts =>
              conv => arg 2; whnf
              refine branch (c := x = "=") (Q := P _) ?_ ?_ <;> intro h
              · subst x
                exact contact ts
              · exact skip _
          · exact skip _
    · exact skip _

theorem cases_panel (s : Panel) (r : Coord) (P : Coord → Panel → Prop)
    (phase : ∀ x, P ["阶段","=",x] (s.write ["阶段","=",x]))
    (cycle : ∀ x, P ["轮","=",x] (s.write ["轮","=",x]))
    (day : ∀ x, P ["日","=",x] (s.write ["日","=",x]))
    (meter : ∀ x, P ["槽","=",x] (s.write ["槽","=",x]))
    (territory : ∀ x, P ["领地","=",x] (s.write ["领地","=",x]))
    (card : ∀ x ts, P ("角色"::x::"="::ts) (s.write ("角色"::x::"="::ts)))
    (attach : ∀ x y, P ["附着",x,"=",y] (s.write ["附着",x,"=",y]))
    (counter : ∀ x k y, P ["实物",x,k,"=",y] (s.write ["实物",x,k,"=",y]))
    (death : ∀ ts, P ("标志"::"死亡"::"="::ts) (s.write ("标志"::"死亡"::"="::ts)))
    (contact : ∀ ts, P ("标志"::"沟通"::"="::ts) (s.write ("标志"::"沟通"::"="::ts)))
    (skip : ∀ x, P x s) : P r (s.write r) := by
  delta Panel.write
  apply panel_branches
  · exact phase
  · exact day
  · exact cycle
  · exact meter
  · exact territory
  · exact card
  · exact counter
  · exact attach
  · exact death
  · exact contact
  · exact skip

end Joint.ModuleSupport.Delta
