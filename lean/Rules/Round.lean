import Rules.Passage
import Calculus.Policy
import Rules.Opening
import Rules.Friendly
import Rules.Event

namespace Rule.Round
open Casting Deal History Flow Stock

def agenda := Event.initial
def fixedFields := ["oldFriends","occurred","used","serial"]
def extra := initial ++ cycleRow ++ openRow ++ actRow ++ forcedRow ++ Dusk.initial ++ Friendly.initial ++ agenda
def reset : Patch :=
  let xs := (initial ++ cycleRow ++ openRow ++ actRow ++ forcedRow ++ Dusk.initial ++ agenda).filter
    fun w => !fixedFields.contains w.1 && w.1 != "roundRule"
  let change := both (owns "WM.R11") (le (.n 2) meter)
  [("blocked",.empty .seq areaT),("roundRule",.cond change (ex "y2") (.lit (.null ruleT)))] ++
    xs.map (fun (k,u) => (k,.lit u))

/-- G9 复原时停止轮内修正、持续效应和未到期任务，保留轮末快照和发生记录。 -/
def retireEffects : Patch :=
  [("roundRule",.lit (.null ruleT)),("soldier",.b false),("virtual",.empty .seq locT),
   ("ignored",.empty .seq placeT),("noHost",.b false),("keyDusk",.empty .seq .nat),
   ("madNight",.b false),("hounds",.empty .seq .nat),("eventBan",.empty .seq cardT),
   ("blockExpiry",.empty .seq (.pair .nat areaT)),("moveLocks",.empty .seq (.pair .nat cardT))]

def body := opening ++ hostStage ++ arrivals ++ placement ++ forced ++ dailyTails ++ optional ++ powerFlow ++
  eventTail ++ shift ++ Dusk.nodes ++ endNodes ++ Event.nodes ++ Friendly.nodes
def pointBudget := budget ++ openBudget ++ forceBudget ++ passageBudget ++ actBudget ++ Dusk.access ++ cycleBudget ++
   [(6,reset.map Prod.fst),(90,retireEffects.map Prod.fst)] ++ Event.access ++ Friendly.access
def roots := forcedRoots ++ actRoots ++ cycleRoots ++ locks ++ Friendly.library ++
  Event.library ++ Dusk.roots ++ Dusk.library ++ Death.flowLibrary ++ Stock.roots ++ Neighborhood.library

def policy : Machine.Policy := [(200,expr "G7.有效第六阶段"),(219,expr "G7.有效巫师")]

def program : Machine.Program :=
  let p := assemble body roots extra pointBudget
  let entry := start.map fun n => if n.point == 6 then
    {n with effect := {n.effect with pre := n.effect.pre ++ reset}} else n
  let ending := duel.map fun n => if n.point == 90 then
    {n with effect := {n.effect with patch := n.effect.patch ++ retireEffects}} else n
  {p with nodes := entry ++ ending ++ body}

end Rule.Round

