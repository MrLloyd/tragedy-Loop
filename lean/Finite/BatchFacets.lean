import Finite.BatchIndependent

/-! G8 的两类实际入口。第一条通路计算每位当事人的可用参数，再筛选
    组合的动作相容性。第二条通路先计算各人的邻域，再取共同位置词。
    两路保留原来源的参数和私信次序。-/
namespace Rule.SameBatch
open Casting

def menuBy (π : Schedule) (lib ds : Library) (s : Snapshot) (env : Row) :=
  ((eval lib s env (.b true)).bind fun a =>
    screened π ds s [(Event.table.arg,a)]).bind fun rows =>
      eval lib s env (Joint.menu "事件参数" (.lit rows))

theorem menu_trace (π : Schedule) {lib ds : Library} (s : Snapshot) (env : Row)
    (found : locate Event.table.key lib = some (Event.table,ds)) :
    Trace π lib s env Event.menu (menuBy π lib ds s env) := by
  unfold menuBy
  exact .series (.sharing found (fun _ => table_proof _ _ _ _))

theorem menu_unchanged (π τ : Schedule) {lib ds : Library} (s : Snapshot) (env : Row)
    (found : locate Event.table.key lib = some (Event.table,ds)) :
    menuBy π lib ds s env = menuBy τ lib ds s env :=
  confluence (menu_trace _ _ _ found) (menu_trace _ _ _ found)

def neighborhoods (π : Schedule) (lib : Library) (s : Snapshot) (env : Row) :=
  batch π lib s env "当事序" Event.tracksIndex (seqT cardT) Event.other

theorem neighborhood_trace (π : Schedule) (lib : Library) (s : Snapshot) (env : Row) :
    Trace π lib s env Event.othersByActor (neighborhoods π lib s env) :=
  .generate (by decide) isolation_independent

def merged (π : Schedule) (lib : Library) (s : Snapshot) (env : Row) :=
  let group := v "分量"
  let notYet := keep "候选" group cardT (no ((v "名单").has (v "候选")))
  (neighborhoods π lib s env).bind fun groups =>
    eval lib s env (.fold "分量" "名单" (.lit groups) Event.noItems ((v "名单").cat notYet))

def width (π : Schedule) (lib : Library) (s : Snapshot) (env : Row) := do
  Unary.len.apply (← merged π lib s env)

theorem width_trace (π : Schedule) (lib : Library) (s : Snapshot) (env : Row) :
    Trace π lib s env Event.unionMembers.size (width π lib s env) := by
  unfold width merged
  exact .unary (.series (neighborhood_trace _ _ _ _))

def requests (π : Schedule) (lib : Library) (s : Snapshot) (env : Row) :=
  batch π lib s env "取参数" Event.frozen Event.impactT (v "取参数").second
theorem payload_trace (π : Schedule) (lib : Library) (s : Snapshot) (env : Row) :
    Trace π lib s env Event.chosenItems (requests π lib s env) :=
  .generate (by decide) selected_independent

def movement (π : Schedule) (lib : Library) (s : Snapshot) (env : Row) :=
  (requests π lib s env).bind fun xs => eval lib s env (Event.allMoves (.lit xs))
def damage (π : Schedule) (lib : Library) (s : Snapshot) (env : Row) :=
  (requests π lib s env).bind fun xs => eval lib s env (Event.allDeaths (.lit xs))
theorem movement_trace (π : Schedule) (lib : Library) (s : Snapshot) (env : Row) :
    Trace π lib s env (Event.allMoves Event.chosenItems) (movement π lib s env) := by
  unfold movement
  exact .series (payload_trace _ _ _ _)
theorem damage_trace (π : Schedule) (lib : Library) (s : Snapshot) (env : Row) :
    Trace π lib s env (Event.allDeaths Event.chosenItems) (damage π lib s env) := by
  unfold damage
  exact .series (payload_trace _ _ _ _)

theorem event_unchanged (π τ : Schedule) (lib : Library) (s : Snapshot) (env : Row) :
    width π lib s env = width τ lib s env ∧
    requests π lib s env = requests τ lib s env ∧
    movement π lib s env = movement τ lib s env ∧
    damage π lib s env = damage τ lib s env :=
  ⟨confluence (width_trace _ _ _ _) (width_trace _ _ _ _),
   confluence (payload_trace _ _ _ _) (payload_trace _ _ _ _),
   confluence (movement_trace _ _ _ _) (movement_trace _ _ _ _),
   confluence (damage_trace _ _ _ _) (damage_trace _ _ _ _)⟩

end Rule.SameBatch
