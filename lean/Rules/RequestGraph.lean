import Rules.PlainRequests

namespace Rule.Ledger
open Casting Deal Deal.Evidence Space.Cost Space.Safety Machine Round Source Agree Event.Evidence
set_option maxRecDepth 24000
set_option maxHeartbeats 1800000

def entrusted := ["五提交","任意提交","御神木提交","友好提交","异界复活","友好复活提交",
  "友好触发增加","妹妹外层触发增加"]

def routing (n : Node) :=
  !settlement n || containsWrite n.effect.pre "adds" implicitGains ||
  (prior n "adds" && (clearedKeys.contains n.key || directKeys.contains n.key ||
    (entrusted.contains n.key && prior n "tokens" && prior n "removes")))

theorem routing_ok : program.nodes.all routing = true := by decide +kernel

theorem generated_requests {c first s t n env}
    (init : Flow.beginGame program Round.extra c = .ok first)
    (reach : Reach program first s) (pos : ∀ x, Reach program first x → Invariant.Position x.now)
    (m : n ∈ program.nodes) (pc : s.pc = pcAt n.key)
    (special : n.key ∈ entrusted → ∀ b, Reads (view (snapshot s)) b →
      Requests (Invariant.entityPlaces s.now) b) :
    Generated s t n env := by
  intro sale mid ids prep d b r
  have info := List.all_eq_true.mp routing_ok n m
  simp only [routing,sale,Bool.not_true,Bool.false_or,Bool.or_eq_true,Bool.and_eq_true,
    List.contains_iff_mem] at info
  have look := r.plus
  rw [view,restrict,visible_lookup tokenAccess.2.1] at look
  rcases info with auto | ⟨before,k⟩
  · obtain ⟨v,e,hit⟩ := written_eval (p := program) (s := snapshot s) (n := n) (env := env)
      d.first (containsWrite_mem auto)
    rw [actual_view m] at e
    have seen := install_present d.installed hit
    cases Option.some.inj (seen.symm.trans look)
    have ready : Scope (view (snapshot s)).now := (active_scope init reach (pos _ reach)).current
    exact certified_requests (Opening.transfer (visible_lookup shared_fields.1 _)
      (Reaction.issued ready (.inl rfl) e))
  rw [d.priorField _ before] at look
  rcases k with (blank|direct)|⟨⟨held,old⟩,minus⟩
  · have zero := blank_before init reach _ pc blank
    have eq := Option.some.inj (zero.symm.trans look)
    apply certified_requests
    rw [← eq]
    exact empty_lines
  · exact certified_requests (ordinary_before init reach pos look _ pc direct)
  apply special held b
  have stock := r.old
  have debit := r.minus
  rw [view,restrict,visible_lookup tokenAccess.1,d.priorField _ old] at stock
  rw [view,restrict,visible_lookup tokenAccess.2.2,d.priorField _ minus] at debit
  constructor
  · rw [view,restrict,visible_lookup tokenAccess.1]; exact stock
  · rw [view,restrict,visible_lookup tokenAccess.2.2]; exact debit
  · rw [view,restrict,visible_lookup tokenAccess.2.1]; exact look

end Rule.Ledger
