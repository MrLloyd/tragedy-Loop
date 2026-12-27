import Rules.EventStock
import Finite.StockDeath
import Rules.EventKeyReach

namespace Rule.Ledger
open Casting Space.Cost Space.Safety Machine Event.Evidence Source
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000

def receipt := expr "G3.收支"
def paid := expr "G3.护余"
def reset := expr "G5.清筹"
def optional := E.cond (empty (f "deathRequests")) receipt paid
def settlement (n : Node) := has n "tokens" receipt || has n "tokens" optional
def tokenShape (n : Node) :=
  (Agree.containsWrite n.effect.pre "tokens" reset && !(n.effect.patch.map Prod.fst).contains "tokens") ||
  (frame n "roster" && prior n "tokens" &&
    (frame n "tokens" || has n "tokens" reset || has n "tokens" paid || settlement n))
theorem tokenShapes : Round.program.nodes.all tokenShape = true := by decide +kernel
theorem tokenAccess :
    grant Round.program.schema 310 .now "tokens" = some Stock.submitT ∧
    grant Round.program.schema 310 .now "adds" = some Stock.submitT ∧
    grant Round.program.schema 310 .now "removes" = some Stock.submitT := by decide +kernel

def bill := pureDef "G3.收支" Stock.submitT Stock.balances
def ward := pureDef "G3.护余" Stock.submitT Death.minusGuards
def clear := pureDef "G5.清筹" Stock.submitT Stock.noCounts

theorem bill_link : locate bill.key Round.program.library =
    some (bill,suffix Round.program.library bill.key) := rfl
theorem ward_link : locate ward.key Round.program.library =
    some (ward,suffix Round.program.library ward.key) := rfl
theorem clear_link : locate clear.key Round.program.library =
    some (clear,suffix Round.program.library clear.key) := rfl

theorem load {mid k} (full : Complete Round.program.schema mid)
    (access : grant Round.program.schema 310 .now k = some Stock.submitT) :
    ∃ xs, (view mid).now.lookup k = some (cells xs) := by
  obtain ⟨x,read,t⟩ := complete_reads full 310 .now _ _ access
  obtain ⟨xs,rfl⟩ := decoded t
  exact ⟨xs,need_hit read⟩

theorem frozen_stock {s u n env mid ids prep} (full : Complete Round.program.schema (snapshot s))
    (d : Layer s u n env mid ids prep) (pre : prior n "tokens" = true) :
    ∃ b, Reads (view mid) b ∧ s.now.lookup "tokens" = some (cells b.old) := by
  have done := install_complete full d.installed
  obtain ⟨old,o⟩ := load done tokenAccess.1
  obtain ⟨minus,m⟩ := load done tokenAccess.2.2
  obtain ⟨plus,p⟩ := load done tokenAccess.2.1
  refine ⟨⟨old,minus,plus⟩,⟨o,m,p⟩,?_⟩
  rw [view,restrict,visible_lookup tokenAccess.1,d.priorField _ pre] at o
  exact o

theorem first_stock {c first}
    (init : Flow.beginGame Round.program Round.extra c = .ok first) : Ready first.now :=
  empty_ready (initial_field init (by decide) (by decide +kernel) rfl)

def Generated (s u : State) (n : Node) (env : Row) :=
  settlement n = true →
  ∀ mid ids prep, Layer s u n env mid ids prep → ∀ b,
    Reads (view mid) b → Requests (Invariant.entityPlaces s.now) b

theorem token_step {s u n env l}
    (full : Complete Round.program.schema (snapshot s)) (m : n.node ∈ Round.program.nodes)
    (run : execute Round.program s n l = .ok u) (bound : bindValues n.binding l.values = .ok env)
    (prev : Ready s.now) (issued : Generated s u n.node (env ++ n.env)) : Ready u.now := by
  have valid := List.all_eq_true.mp tokenShapes _ m
  simp only [tokenShape,Bool.and_eq_true,Bool.or_eq_true] at valid
  rcases valid with ⟨w,after⟩ | ⟨⟨roster,pre⟩,writers⟩
  · obtain ⟨_,_,e,look⟩ := pre_lookup run (Agree.containsWrite_mem w) (by simpa using after)
    obtain ⟨_,_,value⟩ := Event.Bound.call_result clear_link e
    change eval _ _ _ Stock.noCounts = _ at value
    rw [Stock.noCounts,E.empty,eval.eq_1] at value
    cases value
    exact empty_ready look
  have same := same_field run roster
  have sites : Invariant.entityPlaces u.now = Invariant.entityPlaces s.now := by
    simp only [Invariant.entityPlaces,Invariant.entities,Invariant.names,Invariant.items,same]
  rcases writers with ((fixed|zero)|debit)|sale
  · exact prev.preserved (same_field run fixed) same
  · obtain ⟨_,_,_,_,e,look⟩ := committed full m run bound zero
    obtain ⟨_,_,value⟩ := Event.Bound.call_result clear_link e
    change eval _ _ _ Stock.noCounts = _ at value
    rw [Stock.noCounts,E.empty,eval.eq_1] at value
    cases value
    exact empty_ready look
  · obtain ⟨mid,_,_,d⟩ := layer full m run bound (Agree.containsWrite_mem debit)
    obtain ⟨b,seen,held⟩ := frozen_stock full d pre
    obtain ⟨_,e,look⟩ := d.after _ _ (Agree.containsWrite_mem debit)
    obtain ⟨_,_,value⟩ := Event.Bound.call_result ward_link e
    obtain ⟨ys,rfl,h⟩ := paid_good seen.old (prev.with_old held) value
    rw [Ready,sites]
    exact ⟨ys,look,h⟩
  · have proof := issued sale
    have write : ∃ q, (q = receipt ∨ q = optional) ∧ ("tokens",q) ∈ n.node.effect.patch := by
      rcases Bool.or_eq_true_iff.mp sale with a|a
      · exact ⟨_,.inl rfl,Agree.containsWrite_mem a⟩
      · exact ⟨_,.inr rfl,Agree.containsWrite_mem a⟩
    obtain ⟨q,kind,w⟩ := write
    obtain ⟨mid,_,_,d⟩ := layer full m run bound w
    obtain ⟨b,seen,held⟩ := frozen_stock full d pre
    obtain ⟨v,e,look⟩ := d.after _ _ w
    have paths : eval Round.program.library (view mid) (env ++ n.env) receipt = .ok v ∨
        eval Round.program.library (view mid) (env ++ n.env) paid = .ok v := by
      rcases kind with rfl|rfl
      · exact .inl e
      · exact Event.Bound.cond_result e
    rw [Ready,sites]
    rcases paths with a|a
    · obtain ⟨_,_,value⟩ := Event.Bound.call_result bill_link a
      obtain ⟨ys,rfl,h⟩ := balanced seen (prev.with_old held) (proof _ _ _ d b seen) value
      exact ⟨ys,look,h⟩
    · obtain ⟨_,_,value⟩ := Event.Bound.call_result ward_link a
      obtain ⟨ys,rfl,h⟩ := paid_good seen.old (prev.with_old held) value
      exact ⟨ys,look,h⟩

end Rule.Ledger
