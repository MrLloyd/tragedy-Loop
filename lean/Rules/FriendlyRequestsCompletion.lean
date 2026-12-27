import Rules.FriendlyRequestsTreeEdge

namespace Rule.Ledger.Friend
open Space Safety Cost Machine Casting Round Deal Deal.Evidence Friendly Friendly.Evidence Friendly.Evidence.Gift
open Rule.Progress (Transit transit stableField singleWrite same_pc unit_call after state_read)
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000


theorem incoming_of {s m l n env g out k} (e : Transit s m l n env g out)
    (pc : m.pc = pcAt k) : n.node ∈ incoming k :=
  List.mem_filter.mpr ⟨e.mem,List.any_eq_true.mpr ⟨_,e.entry,by
    simp [reaches,e.jump pc]⟩⟩

theorem roster_live {s : State} {pt} (scope : Scope s.now) (full : Complete program.schema (snapshot s))
    (roster : grant program.schema pt .now "roster" = some (.many .seq castT))
    (loc : grant program.schema pt .now "loc" = some (.many .seq locT))
    (dead : grant program.schema pt .now "dead" = some (.many .seq cardT)) :
    Scope (atPoint s pt).now ∧ Roster (atPoint s pt) :=
  ⟨scope_at scope roster loc dead,roster_at full roster⟩

def gainsShape (n : Node) :=
  n.point == 218 && stableField n "roster" && singleWrite n "adds" (expr "G7.完成增加")

theorem gain_ready {c first s b k}
    (verified : verify program = .ok ())
    (init : Flow.beginGame program Round.extra c = .ok first)
    (reach : Reach program first s)
    (scope : ∀ t, Reach program first t → Scope t.now) (pc : s.pc = pcAt k)
    (keys : k = "友好触发增加" ∨ k = "妹妹外层触发增加")
    (r : Reads (Source.view (snapshot s)) b) :
    Requests (Invariant.entityPlaces s.now) b := by
  cases reach with
  | initial =>
    have no : "首队长" ≠ k := by rcases keys with rfl|rfl <;> decide
    exact False.elim (no (same_pc ((initial_pc init).symm.trans pc)))
  | @extend u s l prior edge =>
    obtain ⟨n,_,_,_,e⟩ := transit verified init prior edge
    have graph : (incoming k).all gainsShape := by rcases keys with rfl|rfl <;> decide +kernel
    have shape := List.all_eq_true.mp graph _ (incoming_of e pc)
    simp only [gainsShape,Bool.and_eq_true,beq_iff_eq] at shape
    obtain ⟨_,ev,look⟩ := e.write shape.2
    rw [shape.1.1,unit_call (body := finishGains) ⟨_,_,rfl,rfl,rfl⟩] at ev
    rw [(read_field r).2.1] at look
    cases look
    have grant' : grant program.schema 218 .now "roster" = some (.many .seq castT) := by decide +kernel
    have good := scope_at (s := u) (scope _ prior) grant' (by decide +kernel) (by decide +kernel)
    have same : (atPoint u 218).now.lookup "roster" = s.now.lookup "roster" :=
      (visible_lookup grant' _).trans (e.unchanged shape.1.2).symm
    rw [← places_same same]
    exact certified_requests (work_items ⟨_,_,rfl,rfl,rfl⟩ good ev)

end Rule.Ledger.Friend
