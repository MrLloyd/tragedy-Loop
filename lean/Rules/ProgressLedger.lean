import Rules.ProgressCut
namespace Rule.Progress
open Casting Deal Deal.Evidence Rule.Space Rule.Space.Cost Rule.Space.Safety Machine

def unpaid := ["任意提交","任意死时","任意死时尾","任意死时提交","任意死时再",
  "任意完成","余段复核","尸密","尸密提交","尸密尾"]

def appendAct := (f "actDone").cat (Flow.grantOne (f "pendingAct"))
def conditionalAct := E.cond (no Round.pendingCorpse) appendAct (f "actDone")

def keepAct (n : Node) := stableField n "actDone" && stableField n "pendingAct"
def stableReceipt (n : Node) (g : E) (j : String) :=
  if unpaid.contains n.key then
    if unpaid.contains j then
      keepAct n || (stableField n "pendingAct" && singleWrite n "actDone" conditionalAct &&
        sameE g Round.pendingCorpse)
    else singleWrite n "actDone" appendAct ||
      (singleWrite n "actDone" conditionalAct && sameE g (no Round.pendingCorpse)) ||
      (j == "任意步尾" && sameE g cut && stableField n "demands" && stableField n "winners")
  else stableField n "actDone" && !unpaid.contains j

def accountEntry (n : Node) (g : E) : Target → Bool
  | .jump j => stops.contains n.key || n.key == "复原" || stableReceipt n g j
  | _ => true

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2500000 in
theorem ledger_graph : Round.program.nodes.all (fun n =>
    n.effect.exits.all (fun e => accountEntry n e.1 (target e.2)) &&
      (!["五任意","六友好","九任意"].contains n.key || stableField n "actDone")) = true := by decide +kernel

def HistoryAt (s : State) (xs : List V) :=
  s.now.lookup "actDone" = some (.many .seq Round.stampT xs)

def Owed (k : String) (s : State) (record : Option V) (xs : List V) :=
  if unpaid.contains k then
    HistoryAt s xs ∧ ∃ u, record = some u ∧ s.now.lookup "pendingAct" = some u
  else HistoryAt s (xs ++ record.toList)

theorem receipt_reads {s : State} {xs n u} (m : n ∈ Round.program.nodes)
    (old : HistoryAt s xs) (marked : s.now.lookup "pendingAct" = some u) :
    (view n.point s).now.lookup "actDone" = some (.many .seq Round.stampT xs) ∧
    (view n.point s).now.lookup "pendingAct" = some u := by
  rw [any_view m]
  exact ⟨(window (t := seqT Round.stampT) (by decide +kernel)).trans old,
    (window (t := Round.stampT) (by decide +kernel)).trans marked⟩

theorem saved_receipt {s t n env g out l xs u}
    (edge : Transit s t l n env g out)
    (old : HistoryAt s xs) (marked : s.now.lookup "pendingAct" = some u)
    (write : singleWrite n.node "actDone" appendAct = true ∨
      (singleWrite n.node "actDone" conditionalAct = true ∧ sameE g (no Round.pendingCorpse) = true)) :
    HistoryAt t (xs ++ [u]) := by
  have done : ∃ v, eval Round.program.library (view n.node.point s) (env ++ n.env)
      appendAct = .ok v ∧ t.now.lookup "actDone" = some v := by
    rcases write with yes|⟨guarded,hit⟩
    · exact edge.write yes
    obtain ⟨v,val,look⟩ := edge.write guarded
    have guard := edge.guard
    rw [sameE_eq hit] at guard
    rw [conditionalAct,Death.eval_cond guard,if_pos rfl] at val
    exact ⟨v,val,look⟩
  obtain ⟨_,value,actual⟩ := done
  obtain ⟨a,b⟩ := receipt_reads edge.mem old marked
  rw [appendAct,E.cat,eval.eq_5,Flow.grantOne,E.one,eval.eq_4,field_now a,field_now b] at value
  cases value
  exact actual

theorem ledger_step {c first s t u n env g out l j k record xs}
    (verified : verify Round.program = .ok ())
    (init : Flow.beginGame Round.program Round.extra c = .ok first)
    (reach : Reach Round.program first s)
    (e : Transit s t l n env g out)
    (effective : reviewStep Round.program s Round.policy l = .ok t)
    (off : Off s) (pc : t.pc = pcAt j) (path : Leg t u) (dest : u.pc = pcAt k)
    (key : k ∈ ["五任意","九任意"]) (before : Owed n.node.key s record xs) :
    Owed j t record xs := by
  have graph := List.all_eq_true.mp ledger_graph _ e.mem
  have shape : accountEntry n.node g (target out) = true :=
    List.all_eq_true.mp (Bool.and_eq_true_iff.mp graph).1 _ e.entry
  simp only [e.jump pc,accountEntry,Bool.or_eq_true,List.contains_iff_mem,beq_iff_eq] at shape
  rcases shape with (pivot|reset)|ok
  · exact False.elim (off _ pivot e.pc)
  · have subset : ["五任意","九任意"] ⊆ shifts := by decide
    have sst : shifts ⊆ stops := by decide
    have front := path_front verified init reach (.step off effective path) e.pc dest (sst (subset key))
    exact False.elim ((day_no_reset e.pc (.inr ⟨_,subset key,front⟩)).2 (e.pc.trans (congrArg pcAt reset)))
  unfold stableReceipt at ok
  unfold Owed at before ⊢
  split at before
  · rename_i inside
    rw [if_pos inside] at ok
    obtain ⟨old,stamp,rfl,mark⟩ := before
    split
    · rename_i carry
      rw [if_pos carry] at ok
      rcases Bool.or_eq_true_iff.mp ok with same|changed
      · obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp same
        exact ⟨(e.unchanged a).trans old,_,rfl,(e.unchanged b).trans mark⟩
      · simp only [Bool.and_eq_true] at changed
        obtain ⟨_,value,actual⟩ := e.write changed.1.2
        have test := e.guard
        rw [sameE_eq changed.2] at test
        have no := Event.Evidence.flip_exact (b := no Round.pendingCorpse) (.inr rfl) test
        rw [conditionalAct,Death.eval_cond no,if_neg (by decide),
          field_now (receipt_reads e.mem old mark).1] at value
        cases value
        exact ⟨actual,_,rfl,(e.unchanged changed.1.1).trans mark⟩
    · rename_i ended
      rw [if_neg ended] at ok
      simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at ok
      rcases ok with write|⟨⟨⟨rfl,hit⟩,d⟩,w⟩
      · exact saved_receipt e old mark write
      · exact False.elim (stop_reentry verified init reach e pc path dest key hit d w)
  · rename_i outside
    rw [if_neg outside] at ok
    obtain ⟨same,no⟩ := Bool.and_eq_true_iff.mp ok
    rw [if_neg (by intro yes; rw [yes] at no; cases no)]
    exact (e.unchanged same).trans before

end Rule.Progress
