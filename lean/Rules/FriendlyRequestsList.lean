import Rules.ProgressRevisitReturn
import Rules.EventStockCheck

namespace Rule.Ledger.Friend
open Space Safety Cost Machine Casting Round Deal Deal.Evidence Friendly Friendly.Evidence Friendly.Evidence.Gift
open Rule.Progress (Transit transit stableField singleWrite same_pc unit_call after state_read)
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

def rosterKeys := E.cond (seen "临时工") (.cat (.one .seq (card "临时工？")) names) names

def Roster (s : Snapshot) := ∃ xs, s.now.lookup "roster" = some (.many .seq castT xs) ∧ Elements xs castT

def ListLink (lib : Library) :=
  Linked lib "F1.C" "_单位" rosterKeys ∧ NameLink (after lib "F1.C")

theorem at_entities {s lib} (roster : Roster s) (link : ListLink lib) (env : Row) :
    eval lib s env entities = .ok (.many .seq cardT (Invariant.entities s.now)) := by
  obtain ⟨xs,read,t⟩ := roster
  have keys := names_exact link.2 [("_单位",.b true)] read t
  change eval lib s env (expr "F1.C") = _
  rw [unit_call link.1]
  simp only [rosterKeys,seen,E.has,card,E.key,E.cat,E.one,eval.eq_6,eval.eq_5,
    eval.eq_4,eval.eq_1,keys,Invariant.entities,Invariant.names,Invariant.items,read,
    Bind.bind,Except.bind,Unary.apply,Binary.apply,Pure.pure,Except.pure,List.contains_iff_mem]
  split <;> rfl

theorem roster_at {s pt} (full : Complete program.schema (snapshot s))
    (read : grant program.schema pt .now "roster" = some (.many .seq castT)) :
    Roster (atPoint s pt) := by
  obtain ⟨_,look,t⟩ := state_read full read
  obtain ⟨_,rfl,ok⟩ := typed_many t
  exact ⟨_,(visible_lookup read _).trans look,ok⟩

theorem scope_at {s pt} (scope : Scope s.now)
    (roster : grant program.schema pt .now "roster" = some (.many .seq castT))
    (loc : grant program.schema pt .now "loc" = some (.many .seq locT))
    (dead : grant program.schema pt .now "dead" = some (.many .seq cardT)) :
    Scope (atPoint s pt).now :=
  scope.same (visible_lookup roster _) (visible_lookup loc _) (visible_lookup dead _)

theorem entities_same {r t : Row} (same : r.lookup "roster" = t.lookup "roster") :
    Invariant.entities r = Invariant.entities t := by
  simp only [Invariant.entities,Invariant.names,Invariant.items,same]

theorem places_same {r t : Row} (same : r.lookup "roster" = t.lookup "roster") :
    Invariant.entityPlaces r = Invariant.entityPlaces t := by
  rw [Invariant.entityPlaces,Invariant.entityPlaces,entities_same same]

theorem in_others {lib s env arg out a} (link : LiveLink lib) (scope : Scope s.now)
    (run : eval lib s env (Stock.other arg) = .ok out) (m : Has a out) :
    a ∈ Invariant.entities s.now := by
  exact source_ok link scope run m

theorem work_items {lib s env out} (link : LiveLink lib) (scope : Scope s.now)
    (run : eval lib s env finishGains = .ok out) : Certified s.now out :=
  audit_ok (ctx := []) link scope (any_env _ _) (by decide +kernel : audit [] finishGains line) run

end Rule.Ledger.Friend
